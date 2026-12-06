"""Numerical checks of a pointwise spectral-gap obstruction; NumPy only."""
import json
import numpy as np

def rotation(theta):
    c,s=np.cos(theta),np.sin(theta)
    return np.array([[c,-s],[s,c]])

def run(seed=20261205, samples=10000):
    D=np.zeros((4,4)); D[:2,:2]=rotation(np.pi/3); D[2:,2:]=rotation(2*np.pi/3)
    rng=np.random.default_rng(seed)
    ratios=[]; residual_errors=[]; min_margin=float('inf')
    for _ in range(samples):
        V,_=np.linalg.qr(rng.normal(size=(4,4)))
        a,b,c,d=np.exp(rng.uniform(-3,3,4))
        b,c,d=np.sort([b,c,d]); G=(V*np.array([-a,b,c,d]))@V.T
        defect=np.linalg.norm(D.T@G@D-G,2)
        u=V[:,0]; r=(G+a*np.eye(4))@D@u
        lower=(a+b)*np.sqrt(max(0,1-(u@D@u)**2))
        residual_errors.append(float(np.linalg.norm(r)-lower))
        ratio=defect/(a+b); ratios.append(ratio)
        min_margin=min(min_margin,ratio-np.sqrt(3)/2)
    a,b=.4,1.2; G=np.diag([-a,b,b,b]); sharp=np.linalg.norm(D.T@G@D-G,2)/(a+b)
    assert min_margin>=-1e-12 and abs(sharp-np.sqrt(3)/2)<1e-12
    return dict(seed=seed,samples=samples,analytic_ratio=float(np.sqrt(3)/2),minimum_sample_ratio=float(min(ratios)),median_sample_ratio=float(np.median(ratios)),maximum_sample_ratio=float(max(ratios)),minimum_margin=float(min_margin),minimum_residual_margin=float(min(residual_errors)),sharp_example=dict(a=a,b=b,defect=float(sharp*(a+b)),ratio=float(sharp)),scope='Floating-point checks in h-orthonormal coordinates; no physical measurement or formal proof.')

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
