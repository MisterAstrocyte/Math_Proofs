"""The law for the excess of a thread (measured, not proved):
       ln W(thread) = ln W + v/(4 pi) * Z - c*f^2/A^2,      Z = sum of 1/|x|^3 over the closed loops x of the thread, x not 0
v = 1/(2 sqrt 2) is the volume of one oxygen, A the area of the thread's cross-section (lengths in units of the shortest step that leads from an oxygen to
one with the same surroundings), f = 0 for an even number of bits and 1/2 for an odd one, c a constant that sectors.c measures."""
import math
v=1/(2*math.sqrt(2))
def lattice(kind,p,q,r):
    """Gram matrix (a,b,c) of a reduced basis of the closed loops of the thread (kind c: cubic ice, h: ordinary ice, with the numbers of ice.c)"""
    if kind=='c': G=lambda s,t:s[0]*t[0]+s[1]*t[1]+s[2]*t[2]+.5*(s[0]*t[1]+s[1]*t[0]+s[1]*t[2]+s[2]*t[1]+s[0]*t[2]+s[2]*t[0])
    else: G=lambda s,t:s[0]*t[0]+s[1]*t[1]+.5*(s[0]*t[1]+s[1]*t[0])+8/3*s[2]*t[2]
    g=math.gcd(q,r); d,e=0,0                                        # a basis of the whole solutions of p x + q y + r z = 0
    u=(0,r//g,-q//g)
    # x*p must be divisible by g: x = g/gcd(p,g)
    h=math.gcd(p,g); x=g//h; k=-p*x//g; Q,R=q//g,r//g
    def ext(a,b): return (1,0) if b==0 else (lambda s:(s[1],s[0]-(a//b)*s[1]))(ext(b,a%b))
    y,z=ext(Q,R); w=(x,k*y,k*z); assert p*w[0]+q*w[1]+r*w[2]==0
    a,b=u,w
    while True:                                                     # Gauss reduction
        if G(a,a)>G(b,b): a,b=b,a
        m=round(G(a,b)/G(a,a)); 
        if m==0: break
        b=tuple(b[i]-m*a[i] for i in range(3))
    return G(a,a),G(a,b),G(b,b)
def Z_A(kind,p,q,r,cut=80.):
    a,b,c=lattice(kind,p,q,r); A=math.sqrt(a*c-b*b); s=0; m=int(cut/math.sqrt(a)*1.2)+2; n=int(cut/math.sqrt(c-b*b/a))+2
    for j in range(-n,n+1):
        for i in range(-m,m+1):
            d=a*i*i+2*b*i*j+c*j*j
            if 0<d<=cut*cut: s+=d**-1.5
    return s+2*math.pi/(A*cut),A                                     # the far loops as an integral
def bits(kind,p,q,r): return q+r-p if kind=='c' else 2*q+r
def excess(kind,p,q,r,c):
    Z,A=Z_A(kind,p,q,r); return v*Z/(4*math.pi)-(c/4/A**2 if bits(kind,p,q,r)%2 else 0)
def threads(kind,B):
    if kind=='c': L=[(p,q,B+p-q) for p in range(1,B) for q in range(p+1,B) if 2*q<=B]        # r-q >= p; the others are mirror images
    else: L=[(p,q,B-2*q) for q in range(2,B//2+1) for p in range(1,q//2+1) if B-2*q>0]
    return [t for t in L if any(x%2 for x in t) and math.gcd(math.gcd(*t[:2]),t[2])==1]
