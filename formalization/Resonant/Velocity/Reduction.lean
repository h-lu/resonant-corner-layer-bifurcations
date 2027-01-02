module
public import Resonant.Velocity.Replacement

@[expose] public noncomputable section
namespace Corner.Velocity
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
open Compression
variable {U : Family N} {W : Coeff N} {p q c C M A B L : ℝ} {F G : Line}
open Virial Counting
variable {l : ℝ}
def RemainderBound (T : Collar d) (v : Normal) (D : Set (E N)) (U : Family N) :=
  ∃ χ a, Cutoff χ d.r₀ a ∧ ∃ c > 0, ∃ L > 0,
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ l, |l| ≤ c → ∀ ψ, Mode d h (U h) l ψ →
      let u := rest T D v χ h ψ
      Pairing d u u ≤ L*h^2

theorem projected (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hu : Reference v d D U) (hr : RemainderBound T v D U) :
    Passage.CompressedEstimate v d D U := by
  obtain ⟨χ,a,hχ,b,hb,L,hL,hr⟩ := hr
  obtain ⟨c,hc,C,hC,A,_,h₁⟩ := Virial.control hd hu
  obtain ⟨B,hB⟩ := scales hd
  obtain ⟨M,hM,h₂⟩ := moment_bound (U := U) hd hc hC
  obtain ⟨K,hK,h₃⟩ := uniform_centered hv hd hD hu hχ
  let P := 2 * Major.cost v (fun t => envelope B t ^ 2)
  let R := (2*C+2) * (2*M+P+L) + K
  refine ⟨χ,hχ.cut,min 1 b,lt_min one_pos hb,max L R,lt_max_of_lt_left hL,?_⟩
  filter_upwards [hr,h₁,h₃,uniform_amount hv hd hχ] with h hr hs he hn l hl ψ hm
  have hh := hs.pos
  have hl' := hl.trans (min_le_left ..)
  have hp := project_reg hv hd T hD hχ.cut hh hm.1
  have hq := hr _ (hl.trans (min_le_right ..)) _ hm
  have hm₁ := (second_le hd hh hm.1).trans (mul_le_mul_of_nonneg_left
    (h₂ h hs.toLower l ((le_abs_self _).trans hl') ψ hm) (by norm_num : (0:ℝ) ≤ 2))
  have hm₂ := projected_moment hv hd T hD hχ hB hh hn hm
  have hf := replace_le hs hl' hm hp hm₁ hm₂ hq
  have hg := projected_speed hv T hD hs hχ.cut hm hK.le he
  dsimp only
  constructor
  · rw [mass_defect hv hd T hD hχ.cut hh hm]
    exact hq.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  refine (abs_sub_le _ _ _).trans ((add_le_add hf hg).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hh.le

theorem speed (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hu : Reference v d D U) (hr : RemainderBound T v D U) : Speed v d D U :=
  Passage.complete hv hd hD hu (projected hv hd T hD hu hr)


end Corner.Velocity
