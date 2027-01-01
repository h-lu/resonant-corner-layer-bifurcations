module
public import Resonant.Density.Motion
public import Resonant.Response.Exclude

@[expose] public noncomputable section
namespace Corner.Density
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t H₀ C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}
open Common Crossing RankOne Isolate Recurrence
variable {G : Stage B} {F : Series B v₀ D H L A} {R : Regime ι} {S : ι → Stage B} {K : ℝ}


def sign (σ : Bool) : ℝ := if σ then 1 else -1

lemma sign_abs (σ : Bool) : |sign σ| = 1 := by cases σ <;> simp [sign]

def trial (G : Stage B) (g : Field N) (σ : Bool) (δ : ℝ) :=
  G.p + (δ * sign σ) • g

def direction (G : Stage B) (g : Field N) (h : ℝ) (σ : Bool) (δ : ℝ) : Response.Point B :=
  ⟨G.inverse h,G.vec h,G.error h,currentProfile G h,
    (h⁻¹ * sign σ) • sample B g,G.val h,δ⟩

variable {δ : ℝ}

lemma scaled (hg : ContinuousOn g B.d.closed)
    (hq : Smooth B.d.closed (trial G g σ δ)) (h : ℝ) :
    change G h (restricted B hq) = (direction G g h σ δ).q := by
  apply ContinuousMap.ext
  intro x
  simp only [change,ContinuousMap.smul_apply,ContinuousMap.sub_apply,restricted_apply,trial,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,direction,Response.Point.q,← read_sample B hg x]
  change h⁻¹ * (G.p x + _ - G.p x) = _
  ring

lemma effect (G : Stage B) (g : Field N) (σ : Bool) (δ h : ℝ) :
    (direction G g h σ δ).effect = (h⁻¹ * sign σ) * signal G g h := by
  simp only [direction,Response.Point.effect,mul_smul_comm,map_smul,smul_eq_mul,signal]

lemma signs (hf : G.frame h a b) (hg : 0 < signal G g h) (hd : 0 < δ) (σ : Bool) :
    (direction G g h σ δ).Signs σ := by
  refine ⟨hf.oriented.2,hd,?_⟩
  have hh := hf.margin.reg.pos
  cases σ <;> simp [effect,sign,mul_pos (inv_pos.mpr hh) hg]

lemma inverse_effect (G : Stage B) (g : Field N) (σ : Bool) (δ : ℝ)
    (hh : 0 < h) (hh' : h ≤ 1) (ha : 0 < a) (hs : a / 2 ≤ signal G g h) :
    ‖(direction G g h σ δ).effect⁻¹‖ ≤ 2 * a⁻¹ := by
  rw [Real.norm_eq_abs,abs_inv,effect,abs_mul,abs_mul,sign_abs,mul_one,
    abs_of_pos (inv_pos.mpr hh),abs_of_pos ((half_pos ha).trans_le hs)]
  have hl : a/2 ≤ h⁻¹ * signal G g h := hs.trans
    (le_mul_of_one_le_left ((half_pos ha).le.trans hs) (one_le_inv₀ hh |>.mpr hh'))
  refine (one_div _).symm.le.trans ((one_div_le_one_div_of_le (half_pos ha) hl).trans_eq ?_)
  field_simp

end Corner.Density
