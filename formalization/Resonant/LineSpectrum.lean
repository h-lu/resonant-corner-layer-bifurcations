module
public import Resonant.Dilation

/-! Section 2, with arbitrary positive dilation. -/
public noncomputable section
namespace Corner
open MeasureTheory Filter Topology
set_option autoImplicit false

namespace Dilation

variable {V : Line} {r : ℝ}

lemma difference (r : ℝ) (u : Line) (e : ℕ → Line) {n : ℕ} (a : Fin n → ℝ) :
    (fun t => scale r u t - ∑ i, a i * scale r (e i.val) t) =
      scale r (fun t => u t - ∑ i, a i * e i.val t) := by
  funext t
  simp only [scale,mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem transport (hr : 0 < r) (h : LineSpectrum V) : LineSpectrum (potential r V) := by
  obtain ⟨hc,hw,l,e,hl,ht,he,ho,ha⟩ := h
  have cancel (x : ℝ) : r^2 * (r⁻¹^2 * x) = x := by
    rw [inv_pow,mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne')]
  refine ⟨?_,?_,fun i => r^2 * l i,fun i => scale r (e i),
    fun _ _ hij => mul_le_mul_of_nonneg_left (hl hij) (sq_nonneg _),
    ht.const_mul_atTop (sq_pos_of_pos hr), fun i => classical hr (he i),
    fun i j hij => (product hr _ _).trans (ho i j hij),?_⟩
  · intro a f hf
    have hu := classical (inv_pos.mpr hr) hf
    rw [potential_cancel hr] at hu
    have hm := weak hr (hc _ _ hu)
    rwa [cancel,jet_line (hu.1.differentiable (by decide)),scale_cancel hr] at hm
  · intro a f hf
    have hu := weak (inv_pos.mpr hr) hf
    rw [potential_cancel hr] at hu
    obtain ⟨g,hg,hfg⟩ := hw _ _ hu
    have hm := classical hr hg
    have hk := same hr hfg
    rw [cancel] at hm
    rw [jet_cancel hr,jet_line (hg.1.differentiable (by decide))] at hk
    exact ⟨_,hm,hk⟩
  · intro f hf ε hε
    obtain ⟨n,a,hna⟩ := ha _ (mem (inv_pos.mpr hr) hf) ε hε
    refine ⟨n,a,?_⟩
    have hed := difference r (scale r⁻¹ f) e a
    rw [scale_cancel hr] at hed
    have hsq := square hr (fun s => scale r⁻¹ f s - ∑ i, a i * e i.val s)
    rw [← hed] at hsq
    exact hsq.trans_lt hna

end Dilation

/-- `2. Classical modes and the confining form after any positive dilation. -/
theorem lineSpectrum (V : Line) (hV : Matched V) (κ : ℝ) (hκ : 0 < κ) :
    LineSpectrum (fun s => κ^(2/3 : ℝ) * V (κ^(1/3 : ℝ)*s)) := by
  have hh : κ^(2/3 : ℝ) = (κ^(1/3 : ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hκ.le]
    congr 1
    norm_num
  rw [hh]
  exact Dilation.transport (Real.rpow_pos_of_pos hκ _) (Energy.undilated hV)

end Corner
