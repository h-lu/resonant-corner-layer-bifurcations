module
public import Resonant.ShapeDefect.Data

@[expose] public noncomputable section
namespace Corner.ShapeDefect
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}
open ShapeTaylor
open ShapeMetric (radial_curvature radial_linear radial_second curvature linear second)
variable {l : ℕ}

def Prefix (K : Set ℝ) (j : ℕ) (S : ℕ → Profile) :=
  ∀ i < j, Growing K (1+i) (S i)

def dxs (S : ℕ → Profile) (i : ℕ) := tangent (S i)
def drs (S : ℕ → Profile) (k i : ℕ) := rd (S i) k

lemma Prefix.dx (hs : Prefix K j S) (ho : IsOpen K) : Prefix K j (dxs S) :=
  fun _ hi => (hs _ hi).angle ho

lemma Prefix.dr (hs : Prefix K j S) (k : ℕ) : Prefix K j (drs S k) :=
  fun _ hi => ((hs _ hi).normal k).mono (by omega)

lemma Prefix.order (hs : Prefix K j S) (ho : IsOpen K) : Orderly K 1 (trunc j S) :=
  trunc_order ho hs

lemma Prefix.shorter (hs : Prefix K (j+1) S) : Prefix K j S :=
  fun _ hi => hs _ (by omega)

lemma Prefix.angle_deriv (hs : Prefix K j S) (hr : ρ ∈ K) (x s h : ℝ) :
    HasDerivAt (fun t => trunc j S (ρ,t) s h) (trunc j (dxs S) (ρ,x) s h) x := by
  simp only [trunc_at,dxs]
  exact HasDerivAt.fun_sum fun i hi =>
    ((hs i (Finset.mem_range.mp hi)).dx hr x s).const_mul (h^i)

lemma Prefix.angle_eq (hs : Prefix K j S) (hr : ρ ∈ K) (s h : ℝ) :
    deriv (fun t => trunc j S (ρ,t) s h) = fun t => trunc j (dxs S) (ρ,t) s h :=
  funext fun x => (hs.angle_deriv hr x s h).deriv

lemma Prefix.line_eq (hs : Prefix K j S) (hp : p ∈ Sector K) (s h : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t => trunc j S p t h) s = trunc j (drs S k) p s h := by
  have he : (fun t => trunc j S p t h) =
      (∑ i ∈ Finset.range j, fun t => h^i * S i p t) := by
    ext t
    simp only [trunc_at,Finset.sum_apply]
  have hd (i) (hi : i ∈ Finset.range j) : ContDiffAt ℝ k (fun t => h^i * S i p t) s :=
    contDiffAt_const.mul (((hs i (Finset.mem_range.mp hi)).both.reg.slice hp).contDiffAt.of_le (by simp))
  rw [he,iteratedDeriv_sum hd,trunc_at]
  apply Finset.sum_congr rfl
  intro i _
  exact iteratedDeriv_const_mul_field (h^i) (S i p)

end Corner.ShapeDefect
