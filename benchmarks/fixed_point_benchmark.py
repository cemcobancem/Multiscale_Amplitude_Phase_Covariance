"""Finite toroidal quantum-state benchmarks; requires NumPy. No physical predictions."""
import numpy as np
import json

SQUARE = np.array([(0,0),(1,0),(0,1),(-1,0),(0,-1),(1,1),(-1,1),(-1,-1),(1,-1)])
HEX = np.array([(0,0),(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)])

def state(n, q, beta):
    t1,t2,x,y = q
    Q = np.array([[x,y],[y,(1+y*y)/x]])
    z = -beta*np.einsum('ni,ij,nj->n',n,Q,n)
    p = np.exp(z-z.max()); p /= p.sum()
    return np.sqrt(p)*np.exp(1j*(n@np.array([t1,t2])))

def metric(n,q,beta):
    _,_,x,y=q; m,k=n.T
    a=-beta/2*np.column_stack((m*m-(1+y*y)/x**2*k*k,2*m*k+2*y/x*k*k))
    scores=np.column_stack((n,a)); p=np.abs(state(n,q,beta))**2
    c=scores-p@scores
    C=(c*p[:,None]).T@c
    h=C.copy(); h[:2,2:]=0; h[2:,:2]=0
    return h, C[2:,:2].T

def overlap_metric(n,q,beta,eps=1e-4):
    psi=state(n,q,beta)
    def loss(v):
        # Central overlap loss; projection avoids subtraction of nearly equal scalars.
        vals=[]
        for sign in (-1,1):
            phi=state(n,q+sign*eps*v,beta)
            d=phi-psi*np.vdot(psi,phi)
            vals.append(np.vdot(d,d).real/eps**2)
        return np.mean(vals)
    e=np.eye(4); h=np.diag([loss(v) for v in e])
    for i in range(4):
        for j in range(i):
            h[i,j]=h[j,i]=(loss(e[i]+e[j])-h[i,i]-h[j,j])/2
    return h

def run():
    x=2/np.sqrt(3); out={}
    for name,n,q,D in [('square',SQUARE,np.array([0.,0.,1.,0.]),np.array([[0,-1,0,0],[1,0,0,0],[0,0,-1,0],[0,0,0,-1]])),('hex',HEX,np.array([0.,0.,x,-x/2]),np.array([[0,-1,0,0],[1,1,0,0],[0,0,-1,-1],[0,0,1,0]]))]:
        h,mix=metric(n,q,1.0); hf=overlap_metric(n,q,1.0)
        U=D[:2,:2]; nn=n@np.linalg.inv(U)
        assert {tuple(z) for z in np.rint(nn).astype(int)}=={tuple(z) for z in n}
        vals,V=np.linalg.eigh(h); R=(V*np.sqrt(vals))@V.T; O=R@D@np.linalg.inv(R)
        assert np.all(vals>0) and np.max(np.abs(D.T@h@D-h))<1e-12
        row=dict(modes=len(n),eigenvalues=vals.tolist(),metric_invariance_max=float(np.max(np.abs(D.T@h@D-h))),overlap_error_max=float(np.max(np.abs(h-hf))),odd_even_covariance_max=float(np.max(np.abs(mix))))
        if name=='hex':
            chi=1.1; rng=np.random.default_rng(42); t=rng.normal(size=(5000,4)); t/=np.linalg.norm(t,axis=1)[:,None]
            corr=t@O.T; defects=chi*np.sqrt(np.maximum(0,1-np.einsum('ni,ni->n',t,corr)**2))
            unit=np.eye(4)[0]; exact=chi*np.linalg.norm(np.outer(unit,unit)-np.outer(O.T@unit,O.T@unit),2)
            row.update(chi=chi,analytic_lower_bound=float(chi*np.sqrt(3)/2),sample_min=float(defects.min()),pure_phase_defect=float(exact))
        out[name]=row
    q=np.array([0.2,-0.4,1.3,0.25]); convergence=[]
    for L in (1,2,3,4,6,8):
        n=np.array([(i,j) for i in range(-L,L+1) for j in range(-L,L+1)])
        h,_=metric(n,q,1.0); convergence.append((L,h))
    ref=convergence[-1][1]; out['cutoff_convergence']=[dict(L=L,error_to_L8=float(np.max(np.abs(h-ref)))) for L,h in convergence]
    return out

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
