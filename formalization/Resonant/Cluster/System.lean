module
public import Resonant.Cluster.ComplexField
public import Resonant.Cluster.Project
public import Resonant.Quadratic.Scale
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
abbrev Reader (B : Base N) (k : ℕ) := X B →L[ℝ] E k

def read (β : Weight B) (T : Frame B k) (s : ℝ) : Reader B k :=
  (take β T s).comp (ContinuousLinearMap.mul ℝ (X B) β.square)

/-- The finite and infinite dimensional equations are evaluated on one
complex analytic solution, then restricted to the real slice. -/
structure System (B : Base N) (k : ℕ) where
  frame : Frame B k
  block : MatrixR k
  reader : Reader B k
  inv : Op B
  error : X B

def system (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k)
    (s : ℝ) (p : X B) : System B k :=
  ⟨put T s,D,read β T s,right β h u T D,p⟩

namespace System
variable (P : System B k)

def liftC : FrameC B k := (amp k).extend (field B) P.frame
def kernel : OpC B := (field B).extend (field B) P.inv
def matrix : MatrixC k := (amp k).extend (amp k) P.block
def extract : XC B →L[ℂ] ComplexAmp k := (field B).extend (amp k) P.reader

def drive (ζ : ComplexAmp k) := P.liftC ζ - P.kernel ((field B).up P.error)
def source (r : ℝ) (ζ : ComplexAmp k) := Quadratic.input (r:ℂ) P.kernel (P.drive ζ)
def wave (r : ℝ) (ζ : ComplexAmp k) := Quadratic.answer (r:ℂ) P.kernel (P.drive ζ)
def zC (r : ℝ) (ζ : ComplexAmp k) := P.wave r ζ - P.liftC ζ
def GC (r : ℝ) (ζ : ComplexAmp k) :=
  P.matrix ζ + P.extract ((field B).up P.error + (P.wave r ζ)^2)

def wR (r : ℝ) (ξ : E k) := (field B).re (P.wave r (realAmp ξ))
def zR (r : ℝ) (ξ : E k) := (field B).re (P.zC r (realAmp ξ))
def GR (r : ℝ) (ξ : E k) := (amp k).re (P.GC r (realAmp ξ))

def Good (r : ℝ) (ζ : ComplexAmp k) := Quadratic.Good (r:ℂ) P.kernel (P.drive ζ)

lemma lift_real (ξ : E k) : P.liftC (realAmp ξ) = (field B).up (P.frame ξ) :=
  (amp k).extend_up (field B) P.frame ξ

lemma zR_eq (r : ℝ) (ξ : E k) : P.zR r ξ = P.wR r ξ - P.frame ξ := by
  rw [zR,zC,map_sub,lift_real,RealForm.real,wR]

lemma drive_real (ξ : E k) :
    P.drive (realAmp ξ) = (field B).up (P.frame ξ - P.inv P.error) := by
  rw [drive,P.lift_real,kernel,RealForm.extend_up,map_sub]

lemma equation (hg : P.Good r ζ) :
    P.wave r ζ + P.kernel ((field B).up P.error + (P.wave r ζ)^2) = P.liftC ζ := by
  have he : P.wave r ζ + P.kernel ((P.wave r ζ)^2) = P.drive ζ := hg.solves
  rw [map_add,add_comm (P.kernel _),← add_assoc,he,drive,sub_add_cancel]
end System


end Corner.Cluster
