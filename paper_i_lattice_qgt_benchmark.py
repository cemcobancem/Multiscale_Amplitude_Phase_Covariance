"""Finite lattice QGT check, Python 3 + numpy. No experimental data."""
import numpy as np

def benchmark(tau, beta=1., N=10, eps=1e-5):
    t=np.array([.2,-.4,*tau])
    n=np.array([(i,j) for i in range(-N,N+1) for j in range(-N,N+1)],float)
    def H(t):
        x,y=t[2:]
        return np.array([[1,x],[x,x*x+y*y]])/y
    def state(t):
        A=np.linalg.inv(H(t))
        w=np.exp(-beta*np.einsum('ni,ij,nj->n',n,A,n))
        return np.sqrt(w/w.sum())*np.exp(1j*n@t[:2])
    x,y=t[2:]
    A=np.linalg.inv(H(t))
    K=[np.array([[0,1],[1,2*x]])/y,
       np.array([[-1,-x],[-x,y*y-x*x]])/y**2]
    psi=state(t)
    p=abs(psi)**2
    q=np.column_stack([np.einsum('ni,ij,nj->n',n,A@k@A,n) for k in K])
    f=np.column_stack([n,beta*q/2])
    f=f-p@f
    g=(f.T*p)@f
    g[:2,2:]=0
    g[2:,:2]=0
    d=np.column_stack([(state(t+eps*e)-state(t-eps*e))/(2*eps) for e in np.eye(4)])
    d-=psi[:,None]*(psi.conj()@d)[None,:]
    gfd=(d.conj().T@d).real
    eig=np.linalg.eigvalsh(g)
    error=np.max(abs(g-gfd))
    assert abs(np.vdot(psi,psi)-1)<1e-12
    assert min(eig)>0 and error<1e-7
    print(tau, eig, error)
    return eig,error

if __name__ == '__main__':
    for tau in [(0,1),(.5,np.sqrt(3)/2),(.3,1.4)]:
        benchmark(tau)
