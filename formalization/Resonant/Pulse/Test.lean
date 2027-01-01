module
public import Resonant.Pulse.Dual

@[expose] public noncomputable section
namespace Corner.Pulse
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y : E N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c h r s t C ε L A : ℝ} {H : ℕ → ℝ}
  {v : Normal} {U V : Family N} {f g u w χ η : Line} {q : Field N}
  {ι : Type} {l : Filter ι}


def Test (χ : Line) :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioi 0 ∧ ∀ s, 0 ≤ χ s

lemma negative_test {S : Set ℝ} (hp : S ⊆ Ioi 0) (ht : S ∈ 𝓝 t)
    (hc : Continuous f) (hf : f t < 0) :
    ∃ χ, Test χ ∧ tsupport χ ⊆ S ∧ (∫ x, f x * χ x) < 0 := by
  obtain ⟨b,hb,hs⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem ht
    (hc.continuousAt.eventually (gt_mem_nhds hf)))
  let χ : ContDiffBump t := ⟨b/2,b,half_pos hb,half_lt_self hb⟩
  have he : tsupport (χ : Line) ⊆ S ∩ {x | f x < 0} := by
    rw [χ.tsupport_eq]
    exact hs
  have hs' := he.trans inter_subset_left
  refine ⟨χ,⟨χ.contDiff,χ.hasCompactSupport,hs'.trans hp,fun _ => χ.nonneg⟩,hs',?_⟩
  rw [← neg_pos,← integral_neg]
  apply ((hc.mul χ.continuous).neg).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    χ.hasCompactSupport.mul_left.neg _ (x := t)
  · have he := χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
    change -(f t * χ t) ≠ 0
    simpa only [neg_ne_zero,mul_one,he] using hf.ne
  intro x
  change 0 ≤ -(f x * χ x)
  by_cases hx : χ x = 0
  · simp [hx]
  have hx' : x ∈ tsupport (χ : Line) := subset_tsupport _ hx
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (he hx').2.le χ.nonneg)

lemma lower_root (hv : Calibrated v) : ∃ t > 0, v.lower t = 0 := by
  obtain ⟨C,hC,h⟩ := hv.lower.2.2
  have hh := (abs_le.mp (h C)).1
  rw [abs_of_pos hC] at hh
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hC.le hv.lower.1.continuous.continuousOn
    (show (0:ℝ) ∈ Icc (v.lower 0) (v.lower C) from ⟨hv.lower_zero.le,by linarith⟩)
  refine ⟨t,ht.1.lt_of_ne fun h0 => hv.lower_zero.ne ?_,he⟩
  exact h0.symm ▸ he

theorem tests (hv : Calibrated v) :
    ∃ χ₁ χ₂ d₀ J₂, PulseTests v χ₁ χ₂ d₀ J₂ := by
  obtain ⟨t,ht,he⟩ := lower_root hv
  obtain ⟨u,hu,hw⟩ := dual hv
  have hd : deriv (deriv u) t < 0 := by
    simp only [hu.second,he]
    have := hv.pos t
    nlinarith
  have hc : Continuous (deriv (deriv u)) :=
    (show ContDiff ℝ (1+1) u from hu.1).deriv'.continuous_deriv (by decide)
  obtain ⟨χ₂,h₂,hs₂,hi₂⟩ := negative_test (Ioi_subset_Ioi (half_pos ht).le)
    (Ioi_mem_nhds (half_lt_self ht)) hc hd
  obtain ⟨w,hw,hw'⟩ := hw χ₂ h₂.1 h₂.2.1
  have hx₀ : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 (t/2) := Ioo_mem_nhdsGT (half_pos ht)
  obtain ⟨x,hx,hx'⟩ := (hx₀.and
    (hv.lower.1.continuous.continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds hv.lower_zero))).exists
  have hn : v.lower x * v.φ x ^ 2 < 0 := mul_neg_of_neg_of_pos hx' (pow_pos (hv.pos x) _)
  obtain ⟨χ₁,h₁,hs₁,hi₁⟩ := negative_test Ioo_subset_Ioi_self
    (isOpen_Ioo.mem_nhds hx) (hv.lower.1.continuous.mul (hv.smooth.continuous.pow 2)) hn
  refine ⟨χ₁,χ₂,_,_,?_,?_,rfl,?_,(hw'.trans_lt hi₂).ne,⟨w,hw,rfl⟩⟩
  · intro χ hχ
    simp only [mem_insert_iff,mem_singleton_iff] at hχ
    rcases hχ with rfl|rfl
    · exact h₁
    exact h₂
  · exact Set.disjoint_left.mpr fun _ h h' => (hs₂ h').not_ge (hs₁ h).2.le
  have he' : (fun s => v.lower s * χ₁ s * v.φ s ^ 2) =
      fun s => v.lower s * v.φ s ^ 2 * χ₁ s := funext fun _ => mul_right_comm ..
  rw [he']
  exact mul_pos_of_neg_of_neg (by norm_num) hi₁

end Corner.Pulse
