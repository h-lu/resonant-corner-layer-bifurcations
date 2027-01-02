module
public import Resonant.OneSided.Probe
public import Corner.Control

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


variable {p : Field N}

lemma Probe.perturb (hp : p ∈ CollarMeans d D r) (hg : Probe d D r h g) (a : ℝ) :
    p + a • g ∈ CollarMeans d D r := by
  refine ⟨fun x hx => (hp.1 x hx).add (contDiffAt_const.smul hg.smooth.contDiffAt),fun x hx => ?_⟩
  have hx' : x ∉ d.tube D (Ioo 0 r) := by
    rintro ⟨y,hy,t,ht,he⟩
    exact hx.2 ⟨y,hy,t,Ioo_subset_Icc_self ht,he⟩
  simp [hp.2 hx,hg.support ⟨hx.1,hx'⟩]

lemma Probe.sup (hg : Probe d D r h g) (p : Field N) (ha : |a| ≤ b) :
    SupLE d (p + a • g - p) b := by
  rw [add_sub_cancel_left]
  intro x _
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg.small x)).trans ha

lemma jet_small (N j : ℕ) (hε : 0 < ε) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {d : Data N} {D r g},
      Probe d D r h g → ∀ a : ℝ, |a| ≤ h^C →
        ∀ x, ‖iteratedFDeriv ℝ j (a • g) x‖ < ε := by
  obtain ⟨K,hK,hb⟩ := probe_scale N j
  filter_upwards [eventually_ge_atTop ((↑(2*j) : ℝ) + 1)] with C hC
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,Ioo_mem_nhdsGT (div_pos hε hK)]
    with h hh he d D r g hg a ha x
  have hl := ha.trans (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2.le hC)
  rw [Real.rpow_add hh.1,Real.rpow_natCast,Real.rpow_one] at hl
  rw [iteratedFDeriv_const_smul_apply (a := a) (i := j)
    (hg.smooth.contDiffAt.of_le (by simp)),norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul hl (hb hh.1 hg x) (norm_nonneg _) ((abs_nonneg _).trans hl)).trans_lt ?_
  rw [mul_mul_mul_comm,mul_inv_cancel₀ (pow_ne_zero _ hh.1.ne'),one_mul]
  exact (lt_div_iff₀ hK).mp he.2

theorem small (d : Data N) (n : ℕ) (hε : 0 < ε) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {D r g},
      Probe d D r h g → ∀ a : ℝ, |a| ≤ h^C → ∀ p, Close d n ε (p + a • g) p := by
  filter_upwards [eventually_all.mpr (fun j : Fin (n+1) => jet_small N j hε)] with C hC
  filter_upwards [eventually_all.mpr hC] with h hh D r g hg a ha p
  rw [Close,add_sub_cancel_left]
  exact fun j hj x _ => hh ⟨j,Nat.lt_succ_of_le hj⟩ hg _ ha x

end Corner.OneSided
