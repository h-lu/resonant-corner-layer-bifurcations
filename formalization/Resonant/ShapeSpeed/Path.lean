module
public import Resonant.ShapeStrip.Slices
public import Resonant.GroundBand.Momentum
public import Resonant.FormSpeed.Derivative

@[expose] public noncomputable section
namespace Corner.ShapeSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}

/-- True selects logarithmic time, false logarithmic shape. -/
def path (σ : Bool) (q : Plane) (t : ℝ) : Plane :=
  if σ then (q.1,q.2 * Real.exp t) else (q.1 * Real.exp t,q.2)

@[simp] lemma basepoint (σ : Bool) (q : Plane) : path σ q 0 = q := by
  cases σ <;> simp [path]

lemma smooth_path (σ : Bool) (q : Plane) : ContDiff ℝ ∞ (path σ q) := by
  unfold path
  cases σ <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

lemma along_path {F : Plane → Strip.Field} (hf : OpTime.Local F r q) (σ : Bool) :
    OpTime.Local (F ∘ path σ q) r 0 := by
  have ht : Tendsto (path σ q) (𝓝 0) (𝓝 q) := by
    simpa using (smooth_path σ q).continuous.tendsto 0
  filter_upwards [ht.eventually hf] with t he
  refine ⟨fun p => ?_,he.2⟩
  exact (he.1 p).comp (f := fun w : ℝ × Plane => (path σ q w.1,w.2)) (t,p)
    (((smooth_path σ q).comp contDiff_fst).prodMk contDiff_snd).contDiffAt

def matrix (B : Block v P) (S : Scale) (i j : Axis) (q : Plane) : Strip.Field :=
  Strip.correction S (B.Y q.1) q.2 i j

def rate (B : Block v P) (S : Scale) (σ : Bool) (q : Plane) (i j : Axis) :=
  FormSpeed.dot (matrix B S i j ∘ path σ q) 0

def variation (B : Block v P) (S : Scale) (σ : Bool) (q : Plane) : Op S :=
  ∑ i, ∑ j, entry S (rate B S σ q i j) i j

lemma regular_rate (H : B.OpenAt q.1 q.2) (S : Scale) (σ : Bool) (i j : Axis) :
    Good (rate B S σ q i j) :=
  (FormSpeed.local_derivative (along_path (F := matrix B S i j)
    (q := q) (H.local_field S i j) σ)).1

lemma patch_deriv (H : B.OpenAt q.1 q.2) (u : graph S.A) (σ : Bool) :
    HasDerivAt (fun t => energy (patch S (B.Y (path σ q t).1) (path σ q t).2) u)
      (energy (variation B S σ q) u) 0 := by
  simp only [energy,patch,variation,sum_apply,inner_sum,Complex.re_sum]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    FormSpeed.entry_deriv (along_path (F := matrix B S i j) (q := q)
      (H.local_field S i j) σ) u i j

end Corner.ShapeSpeed
