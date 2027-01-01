module
public import Resonant.RankOne.Minimum

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


open Corner.Germ
variable {J : ℕ → ℕ} {K H₀ δ p₀ : ℝ} {W : ℝ × ℝ → Field N}

def track {Y : Type} (H : ℕ → ℝ) (J : ℕ → ℕ) (F : ℕ → ℝ → ℝ → Y)
    (w : ℕ × ℝ) := F (J w.1) (H w.1) w.2

def power (H : ℕ → ℝ) (K : ℝ) (w : ℕ × ℝ) := H w.1 ^ K

def curve (B : Base N) (U : Family N) (H : ℕ → ℝ) (J : ℕ → ℕ) (K : ℝ) :=
  track H J (fun i h => params B U i h (h^K))

def spanCurve (B : Base N) (U : Family N) (H : ℕ → ℝ) (J : ℕ → ℕ) (K : ℝ) :=
  track H J (fun i h => spanY B U i h (h^K))

def horizontal (H : ℕ → ℝ) (K : ℝ) (w : ℕ × ℝ) := (power H K w)^5

def Controlled (B : Base N) (U : Family N) (hh : Down H) (J : ℕ → ℕ) (K : ℝ) :=
  Morse.Rates (regime hh) (ScalarModel.form (X B)) (curve B U H J K)
    (horizontal H K) (spanCurve B U H J K)

def moveTime (H : ℕ → ℝ) (w : ℕ × ℝ) := timeH (H w.1) w.2

lemma dual_cost {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : ι → Y} (P : Y →L[ℝ] Y →L[ℝ] ℝ) (hv : Cost R false v) :
    Cost R false (fun i => P (v i)) := hv.clm P

namespace Prepared
variable (hp : Prepared B U H J L A₀ c)
include hp

lemma level_cost : Cost (regime hp.down) true
    (fun i => level B U (J i.1) (moveTime H i)) := by
  obtain ⟨ε,he,hs⟩ := interval B hp.reg
  have hg : SeqFlat H (fun i => level B U (J i) (H i)) := by
    simpa only [value_zero] using hp.start
  exact level_flat (I := fun i => J i.1) hs he hp.weights (short_time hp.down)
    (at_center hp.down hg)

lemma inverse_mass : Cost (regime hp.down) false
    (fun i => (mass B U (J i.1) (H i.1) i.2)⁻¹) := by
  apply Cost.of_le ((inv_power (regime hp.down) A₀).mul_left (Cost.const _ (2:ℝ)))
  filter_upwards [hp.scope.frames] with i hi
  have he : 0 < H i.1 ^ A₀ := Real.rpow_pos_of_pos (hp.down.1 i.1) _
  have hh : H i.1 ^ A₀ / 2 < mass B U (J i.1) (H i.1) i.2 := hi.lower
  have hpos : 0 < mass B U (J i.1) (H i.1) i.2 := hi.oriented.2
  rw [Real.norm_of_nonneg (inv_pos.mpr hpos).le]
  change _ ≤ ‖2 * (H i.1 ^ A₀)⁻¹‖
  refine (one_div _).symm.le.trans ((one_div_le_one_div_of_le (half_pos he) hh.le).trans ?_)
  exact (show 1 / (H i.1 ^ A₀ / 2) = 2 * (H i.1 ^ A₀)⁻¹ by field_simp).le.trans
    (le_abs_self _)

lemma vector_cost : Cost (regime hp.down) false
      (fun i => vector B U (J i.1) (moveTime H i)) := hp.scope.line.vec
lemma moment_cost : Cost (regime hp.down) false (track H J (mass B U)) :=
    pair_right hp.vector_cost (hp.vector_cost.mul hp.vector_cost)
lemma test_cost : Cost (regime hp.down) false
      (fun i => pair B (vector B U (J i.1) (moveTime H i))) :=
  dual_cost (Y := X B) (pair B) hp.vector_cost

lemma residual_cost : Cost (regime hp.down) true (fun i => err B U (moveTime H i)) :=
    from_move hp.scope.time (err_cost hp.flat (move hp.scope.time))
lemma operator_cost : Cost (regime hp.down) false
      (fun i => op B U (J i.1) (moveTime H i)) := hp.scope.op_cost

lemma bounds : ScalarModel.Bounds (A := X B) (regime hp.down) (track H J (mass B U))
    (fun i => level B U (J i.1) (moveTime H i)) (fun i => op B U (J i.1) (moveTime H i))
    (fun i => vector B U (J i.1) (moveTime H i)) (fun i => err B U (moveTime H i))
    (fun i => pair B (vector B U (J i.1) (moveTime H i))) := by
  exact ⟨hp.scope.frames.mono fun _ hi => hi.oriented.2,hp.moment_cost,hp.inverse_mass,hp.level_cost,
    hp.operator_cost,hp.vector_cost,hp.residual_cost,hp.test_cost⟩

lemma controlled : ∀ᶠ K : ℝ in atTop, Controlled B U hp.down J K := by
  filter_upwards [hp.bounds.shrinks] with K hk
  exact hp.bounds.rates ((regime hp.down).pos.mono fun _ hi => Real.rpow_pos_of_pos hi K)
    (Cost.power (regime hp.down) K) (inv_power (regime hp.down) K) hk
end Prepared

end Corner.RankOne
