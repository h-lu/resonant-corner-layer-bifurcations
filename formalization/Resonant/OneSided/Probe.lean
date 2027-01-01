module
public import Resonant.OneSided.Ball
public import Resonant.Outside.Test

@[expose] public noncomputable section
namespace Corner.OneSided
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {x y z w : E N} {D : Set (E N)} {f g φ : Field N}
  {i j n M : ℕ} {a b c h r s t R C ε : ℝ} {v : Normal} {U : Family N}
  {ι : Type} {l : Filter ι} {𝓕 : Ultrafilter ι} {e H : ι → ℝ}
  {b₀ X : ι → E N} {ψ : ι → Field N}


/-- The test is supported strictly inside the open side of the prescribed collar. -/
structure Probe (d : Data N) (D : Set (E N)) (r h : ℝ) (g : Field N) : Prop where
  shape : ∃ z : E N, ∃ c : ℝ, |c| = 1 ∧ g = c • test (h^2) z
  support : EqOn g 0 (d.closed \ d.tube D (Ioo 0 r))

lemma test_smooth (h : ℝ) (z : E N) : ContDiff ℝ ∞ (test h z) :=
  (bump N).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

lemma Probe.smooth (hp : Probe d D r h g) : ContDiff ℝ ∞ g := by
  obtain ⟨z,c,_,rfl⟩ := hp.shape
  exact contDiff_const.smul (test_smooth _ _)

lemma Probe.small (hp : Probe d D r h g) (x) : |g x| ≤ 1 := by
  obtain ⟨z,c,hc,rfl⟩ := hp.shape
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,hc,one_mul,abs_of_nonneg (test_nonneg ..)]
  exact test_le ..

lemma test_scale (N n : ℕ) : ∃ K > (0:ℝ), ∀ h : ℝ, 0 < h → ∀ z x : E N,
    ‖iteratedFDeriv ℝ n (test (h^2) z) x‖ ≤ (h^(2*n))⁻¹*K := by
  obtain ⟨K,hK⟩ := ((bump N).hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
    ((show ContDiff ℝ ∞ (bump N : Field N) from (bump N).contDiff).continuous_iteratedFDeriv (by simp))
  refine ⟨max 1 K,lt_max_of_lt_left one_pos,fun h hh z x => ?_⟩
  have hd : ContDiff ℝ n (bump N : Field N) := (bump N).contDiff (n := n)
  change ‖iteratedFDeriv ℝ n (fun x => (bump N) ((h^2)⁻¹ • (x-z))) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub (f := fun u => (bump N) ((h^2)⁻¹ • u)),
    iteratedFDeriv_comp_const_smul _ hd, norm_smul,Real.norm_of_nonneg (by positivity),
    inv_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left ((hK _).trans (le_max_right ..)) (by positivity)

lemma probe_scale (N n : ℕ) : ∃ K > (0:ℝ), ∀ {d : Data N} {D r h g},
    0 < h → Probe d D r h g → ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ (h^(2*n))⁻¹*K := by
  obtain ⟨K,hK,h⟩ := test_scale N n
  refine ⟨K,hK,?_⟩
  intro d D r a g ha hg x
  obtain ⟨z,c,hc,rfl⟩ := hg.shape
  rw [iteratedFDeriv_const_smul_apply (a := c) (i := n)
    ((test_smooth (a^2) z).contDiffAt.of_le (by simp)),norm_smul,Real.norm_eq_abs,hc,one_mul]
  exact h a ha z x

end Corner.OneSided
