// Rigorous positivity of P(x;v,u,w) for |x|<=h, |v|,|u|,|w|<=1, or of the symmetric matrix [[A,C],[C,B]] (A>0 and AB-CC>0).
// Each polynomial is given by doubles c[j][q] (coefficient of x^j v^ex[q][0] u^ex[q][1] w^ex[q][2]) and one number err: the true function differs from
// the one with these doubles by at most err on the whole domain.  S = sum |c[j][q]| h^j bounds the function and every partial sum met below.
// h has at most 21 binary digits and x is halved at most 30 times, the other variables start from [-1,1]: all centres and half widths are exact.
// Boxes are cut until the Taylor polynomial of order two at the centre, minus a bound for all higher terms, is positive.
// Rounding: every number computed below is a sum of products; no path has more than 400 operations, and the same sum with absolute values is at
// most S (or S_A S_B + S_C S_C for the determinant); so its error is below 400*2^-53*S < 5e-14 S. The constants 1e-12 and 1e-11 cover this with a wide margin.
// build: g++ -O3 -march=native -ffp-contract=off -shared -fPIC -o poscheck.so poscheck.cpp      (no -ffast-math)
#include <cmath>
#include <cstring>
#include <algorithm>
using namespace std;
namespace {
const int MD = 48, MQ = 200, PW = 10;
struct Poly { int deg; const double *c; double err, S, e; };   // e = err + rounding
struct Loc { double p[3][MQ]; double r[MQ]; };                 // orders 0,1,2 in y and the sum of |orders >= 3|, for x = x0 + dx y
const int I6[6] = {0, 0, 0, 1, 1, 2}, J6[6] = {1, 2, 3, 2, 3, 3};   // products of two different variables of (y,v,u,w)
struct Ctx {
  int nm, np, nb; const int *ex; double h; Poly P[3]; long work, maxwork; double eD; double fail[5];
  void shift(const Poly &P, double x0, double dx, Loc &L) const {
    static thread_local double b[MD][MQ]; int d = P.deg;
    for (int j = 0; j <= d; j++) memcpy(b[j], P.c + j * nm, sizeof(double) * nm);
    if (x0 != 0) for (int k = 0; k <= d; k++) for (int j = d - 1; j >= k; j--) for (int q = 0; q < nm; q++) b[j][q] += x0 * b[j + 1][q];
    for (int q = 0; q < nm; q++) L.r[q] = 0;
    double s = 1;
    for (int k = 0; k <= d; k++) {
      if (k < 3) { for (int q = 0; q < nm; q++) L.p[k][q] = b[k][q] * s; }
      else { for (int q = 0; q < nm; q++) L.r[q] += fabs(b[k][q]) * s; }
      s *= dx;
    }
    for (int k = d + 1; k < 3; k++) for (int q = 0; q < nm; q++) L.p[k][q] = 0;
  }
};
struct Base { double c0[MQ], g[3][MQ], hh[3][MQ], x[3][MQ], r3[MQ], r2[MQ], r1[MQ], full[MQ]; };   // x: products (v,u),(v,w),(u,w)
void base(const Ctx &C, const double *z, const double *d, Base &B) {
  double p[3][PW], a[3][PW], f[3][PW];
  for (int k = 0; k < 3; k++) { p[k][0] = a[k][0] = f[k][0] = 1; for (int i = 1; i < PW; i++) { p[k][i] = p[k][i - 1] * z[k]; a[k][i] = fabs(p[k][i]); f[k][i] = f[k][i - 1] * (fabs(z[k]) + d[k]); } }
  for (int q = 0; q < C.nm; q++) {
    const int *e = C.ex + 3 * q; double g1[3], g2[3], G1[3], G2[3];   // factors of the first and second derivative of every variable, with and without sign
    for (int k = 0; k < 3; k++) { int i = e[k]; g1[k] = i > 0 ? i * p[k][i - 1] * d[k] : 0; G1[k] = fabs(g1[k]); g2[k] = i > 1 ? 0.5 * i * (i - 1) * p[k][i - 2] * d[k] * d[k] : 0; G2[k] = fabs(g2[k]); }
    double P0 = p[0][e[0]], P1 = p[1][e[1]], P2 = p[2][e[2]], A0 = fabs(P0), A1 = fabs(P1), A2 = fabs(P2);
    B.c0[q] = P0 * P1 * P2; B.g[0][q] = g1[0] * P1 * P2; B.g[1][q] = P0 * g1[1] * P2; B.g[2][q] = P0 * P1 * g1[2];
    B.hh[0][q] = g2[0] * P1 * P2; B.hh[1][q] = P0 * g2[1] * P2; B.hh[2][q] = P0 * P1 * g2[2]; B.x[0][q] = g1[0] * g1[1] * P2; B.x[1][q] = g1[0] * P1 * g1[2]; B.x[2][q] = P0 * g1[1] * g1[2];
    double F = f[0][e[0]] * f[1][e[1]] * f[2][e[2]], o0 = A0 * A1 * A2, o1 = G1[0] * A1 * A2 + A0 * G1[1] * A2 + A0 * A1 * G1[2],
           o2 = G2[0] * A1 * A2 + A0 * G2[1] * A2 + A0 * A1 * G2[2] + G1[0] * G1[1] * A2 + G1[0] * A1 * G1[2] + A0 * G1[1] * G1[2];
    B.full[q] = F; B.r1[q] = max(0.0, F - o0) + 1e-13 * F; B.r2[q] = max(0.0, F - o0 - o1) + 1e-13 * F; B.r3[q] = max(0.0, F - o0 - o1 - o2) + 1e-13 * F;   // F and the o's carry at most 30 roundings each
  }
}
struct Tay { double f, g[4], h[4], x[6], R; };                 // value, first orders in (y,v,u,w), squares, products, bound of the rest
inline double dot(const double *a, const double *b, int n) { double r = 0; for (int i = 0; i < n; i++) r += a[i] * b[i]; return r; }
inline double adot(const double *a, const double *b, int n) { double r = 0; for (int i = 0; i < n; i++) r += fabs(a[i]) * b[i]; return r; }
void tay(const Ctx &C, const Loc &L, const Base &B, Tay &T) {
  int n = C.nm; T.f = dot(L.p[0], B.c0, n); T.g[0] = dot(L.p[1], B.c0, n); T.h[0] = dot(L.p[2], B.c0, n);
  for (int k = 0; k < 3; k++) { T.g[k + 1] = dot(L.p[0], B.g[k], n); T.h[k + 1] = dot(L.p[0], B.hh[k], n); T.x[k] = dot(L.p[1], B.g[k], n); T.x[k + 3] = dot(L.p[0], B.x[k], n); }
  T.R = adot(L.p[0], B.r3, n) + adot(L.p[1], B.r2, n) + adot(L.p[2], B.r1, n) + dot(L.r, B.full, n);
}
inline double pmin(double g, double h, double &at) { if (h > 0 && fabs(g) < 2 * h) { at = -g / (2 * h); return -g * g / (4 * h); } at = g > 0 ? -1 : 1; return h - fabs(g); }
double low(const Tay &T, double *at) { double r = T.f - T.R; for (int i = 0; i < 6; i++) r -= fabs(T.x[i]); for (int i = 0; i < 4; i++) r += pmin(T.g[i], T.h[i], at[i]); return r; }
void det(const Tay &A, const Tay &B, const Tay &C, Tay &D) {
  D.f = A.f * B.f - C.f * C.f;
  for (int i = 0; i < 4; i++) { D.g[i] = A.f * B.g[i] + A.g[i] * B.f - 2 * C.f * C.g[i]; D.h[i] = A.f * B.h[i] + A.h[i] * B.f + A.g[i] * B.g[i] - 2 * C.f * C.h[i] - C.g[i] * C.g[i]; }
  for (int i = 0; i < 6; i++) { int p = I6[i], q = J6[i]; D.x[i] = A.f * B.x[i] + A.x[i] * B.f + A.g[p] * B.g[q] + A.g[q] * B.g[p] - 2 * C.f * C.x[i] - 2 * C.g[p] * C.g[q]; }
  double a1 = 0, a2 = 0, b1 = 0, b2 = 0, c1 = 0, c2 = 0;
  for (int i = 0; i < 4; i++) { a1 += fabs(A.g[i]); b1 += fabs(B.g[i]); c1 += fabs(C.g[i]); a2 += fabs(A.h[i]); b2 += fabs(B.h[i]); c2 += fabs(C.h[i]); }
  for (int i = 0; i < 6; i++) { a2 += fabs(A.x[i]); b2 += fabs(B.x[i]); c2 += fabs(C.x[i]); }
  D.R = a1 * b2 + a2 * b1 + a2 * b2 + A.R * (fabs(B.f) + b1 + b2 + B.R) + B.R * (fabs(A.f) + a1 + a2) + 2 * c1 * c2 + c2 * c2 + C.R * (2 * fabs(C.f) + 2 * c1 + 2 * c2 + C.R);
}
double val(const Ctx &C, const Poly &P, double x, const double *z) {
  double p[3][PW]; for (int k = 0; k < 3; k++) { p[k][0] = 1; for (int i = 1; i < PW; i++) p[k][i] = p[k][i - 1] * z[k]; }
  double m[MQ]; for (int q = 0; q < C.nm; q++) m[q] = p[0][C.ex[3 * q]] * p[1][C.ex[3 * q + 1]] * p[2][C.ex[3 * q + 2]];
  double r = 0; for (int j = P.deg; j >= 0; j--) r = r * x + dot(P.c + j * C.nm, m, C.nm); return r;
}
bool rec(Ctx &C, const Loc *L, double x0, double dx, const double *z, const double *d, int dep, int xd) {
  if (++C.work > C.maxwork) { C.fail[0] = 2; C.fail[1] = x0; for (int k = 0; k < 3; k++) C.fail[2 + k] = z[k]; return false; }
  Base B; base(C, z, d, B); Tay T[4]; for (int i = 0; i < C.np; i++) tay(C, L[i], B, T[i]);
  double at[4], l = low(T[0], at) - C.P[0].e, e = C.P[0].e; const Tay *Z = &T[0]; bool ok = l > 0;
  if (ok && C.np == 3) { det(T[0], T[1], T[2], T[3]); l = low(T[3], at) - C.eD; Z = &T[3]; ok = l > 0; e = C.eD; }
  if (ok) return true;
  { double x = x0 + dx * at[0], y[3]; for (int k = 0; k < 3; k++) y[k] = z[k] + d[k] * at[k + 1];
    double v = val(C, C.P[0], x, y); if (Z == &T[3]) { double b = val(C, C.P[1], x, y), c = val(C, C.P[2], x, y); v = v * b - c * c; }
    if (v <= e || dep > 70) { C.fail[0] = v <= e ? 1 : 3; C.fail[1] = x; for (int k = 0; k < 3; k++) C.fail[2 + k] = y[k]; return false; } }
  double V[4]; for (int i = 0; i < 4; i++) V[i] = fabs(Z->g[i]) + 2 * fabs(Z->h[i]); for (int i = 0; i < 6; i++) { V[I6[i]] += fabs(Z->x[i]); V[J6[i]] += fabs(Z->x[i]); }
  int k = 0; for (int i = 1; i < 4; i++) if (V[i] > V[k]) k = i;
  if (k) { double y[3], g[3]; for (int s = -1; s <= 1; s += 2) { for (int i = 0; i < 3; i++) { y[i] = z[i]; g[i] = d[i]; } g[k - 1] = d[k - 1] / 2; y[k - 1] = z[k - 1] + s * d[k - 1] / 2; if (!rec(C, L, x0, dx, y, g, dep + 1, xd)) return false; } return true; }
  if (xd >= 30) { C.fail[0] = 3; C.fail[1] = x0; for (int i = 0; i < 3; i++) C.fail[2 + i] = z[i]; return false; }
  Loc M[3]; for (int s = -1; s <= 1; s += 2) { for (int i = 0; i < C.np; i++) C.shift(C.P[i], x0 + s * dx / 2, dx / 2, M[i]); if (!rec(C, M, x0 + s * dx / 2, dx / 2, z, d, dep + 1, xd + 1)) return false; }
  return true;
}
void setup(Ctx &C, int np, int deg, int nm, const int *ex, double h, const double *c, const double *err) {
  C.np = np; C.nm = nm; C.ex = ex; C.h = h;
  for (int i = 0; i < np; i++) { Poly &P = C.P[i]; P.deg = deg; P.c = c + (size_t)i * (deg + 1) * nm; P.err = err[i]; double s = 0, t = 1; for (int j = 0; j <= deg; j++) { double a = 0; for (int q = 0; q < nm; q++) a += fabs(P.c[j * nm + q]); s += a * t; t *= h; } P.S = s * (1 + 1e-10); P.e = P.err * (1 + 1e-10) + 1e-12 * P.S; }
  if (np == 3) { double a = C.P[0].S, b = C.P[1].S, d = C.P[2].S; C.eD = (C.P[0].e * (b + C.P[1].e) + C.P[1].e * a + C.P[2].e * (2 * d + C.P[2].e) + 1e-11 * (a * b + d * d)) * (1 + 1e-10); }
}
}
extern "C" {
// returns 1 if proved; else 0 and out = (kind, x, v, u, w, work): kind 1 = the function is not positive there (or below the error), 2 = too much work, 3 = too deep
int poscheck(int np, int deg, int nm, const int *ex, double h, const double *c, const double *err, long maxwork, double *out) {
  if (deg >= MD || nm > MQ) return -1;
  { int e; double m = ldexp(frexp(h, &e), 21); if (m != floor(m)) return -1; }
  for (int q = 0; q < 3 * nm; q++) if (ex[q] >= PW || ex[q] < 0) return -1;
  Ctx C; setup(C, np, deg, nm, ex, h, c, err); C.work = 0; C.maxwork = maxwork; Loc L[3]; for (int i = 0; i < np; i++) C.shift(C.P[i], 0, h, L[i]);
  double z[3] = {0, 0, 0}, d[3] = {1, 1, 1}; bool hv = false; for (int q = 0; q < nm; q++) hv |= ex[3 * q] > 0; if (!hv) d[0] = 0;
  bool ok = rec(C, L, 0, h, z, d, 0, 0); out[5] = (double)C.work; if (!ok) for (int i = 0; i < 5; i++) out[i] = C.fail[i]; return ok ? 1 : 0;
}
// search only: the lowest value of P/S or of det/(A B) on a grid, refined; out = (value, x, v, u, w)
void lowest(int np, int deg, int nm, const int *ex, double h, const double *c, const double *err, int nx, int nu, double *out) {
  Ctx C; setup(C, np, deg, nm, ex, h, c, err); bool hv = false; for (int q = 0; q < nm; q++) hv |= ex[3 * q] > 0; int nv = hv ? 9 : 1;
  auto f = [&](const double *p) { double a = val(C, C.P[0], p[0], p + 1); if (np == 1) return a / C.P[0].S; double b = val(C, C.P[1], p[0], p + 1), d = val(C, C.P[2], p[0], p + 1); if (a <= 0 || b <= 0) return -1 + min(a / C.P[0].S, b / C.P[1].S); return (a * b - d * d) / (a * b); };
  double best = 1e300, X[4] = {0, 0, 0, 0}, p[4];
  for (int i = 0; i < nx; i++) for (int g = 0; g < nv; g++) for (int j = 0; j < nu; j++) for (int k = 0; k < nu; k++) { p[0] = -h * cos(M_PI * i / (nx - 1)); p[1] = nv > 1 ? -1 + 2.0 * g / (nv - 1) : 0; p[2] = nu > 1 ? -1 + 2.0 * j / (nu - 1) : 0; p[3] = nu > 1 ? -1 + 2.0 * k / (nu - 1) : 0; double v = f(p); if (v < best) { best = v; memcpy(X, p, sizeof X); } }
  double st[4] = {2 * h / (nx - 1), hv ? 0.125 : 0, nu > 1 ? 1.0 / (nu - 1) : 1, nu > 1 ? 1.0 / (nu - 1) : 1}, lim[4] = {h, 1, 1, 1};
  for (int it = 0; it < 80; it++) { bool mv = false; for (int d = 0; d < 8; d++) { memcpy(p, X, sizeof X); p[d / 2] += (d % 2 ? -1 : 1) * st[d / 2]; if (fabs(p[d / 2]) > lim[d / 2]) p[d / 2] = p[d / 2] > 0 ? lim[d / 2] : -lim[d / 2]; double v = f(p); if (v < best) { best = v; memcpy(X, p, sizeof X); mv = true; } } if (!mv) for (int d = 0; d < 4; d++) st[d] /= 2; }
  out[0] = best; for (int i = 0; i < 4; i++) out[1 + i] = X[i];
}
}
