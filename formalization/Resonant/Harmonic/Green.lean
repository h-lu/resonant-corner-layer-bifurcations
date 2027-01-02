module
public import Resonant.Harmonic.Neumann

@[expose] public noncomputable section
namespace Corner.Harmonic
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}
open Physical Outside
variable {i j : Fin N} {F : E N →ₗ[ℝ] E N}
open Flatten
variable {m j₀ : ℕ} {w v₀ e₀ : E N} {F₀ G₀ : Field N}

open ShellPolar

lemma symmetric (hd : Geometry d) (hp : ClassicalField d p) (hq : ClassicalField d q) :
    (∫ x in d.Ω, Lap p x * q x - Lap q x * p x) = 0 := by
  obtain ⟨_,hp'⟩ := Physical.classical hd (f := p) fun x hx => (hp.1 x hx).of_le (by decide)
  obtain ⟨_,hq'⟩ := Physical.classical hd (f := q) fun x hx => (hq.1 x hx).of_le (by decide)
  have h := integral_sub (int_green hd hp.1 hq'.sobolev) (int_green hd hq.1 hp'.sobolev)
  rw [green hd hp hq'.sobolev,green hd hq hp'.sobolev,sub_zero] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
  simp only [fieldJet,real_inner_comm (_root_.gradient q x)]
  ring

lemma radial_pos {w : Line} (h : ContinuousOn w (Icc (1/2) (3/2)))
    (hp : ∀ t ∈ Ioo (1/2) (3/2), 0 < w t) (N : ℕ) : 0 < radialInt N w := by
  have he : ContinuousOn (fun t => (1+t)^(N-1) * w (1+t)) spanC := by
    refine (continuousOn_const.add continuousOn_id).pow _ |>.mul
      (h.comp (continuousOn_const.add continuousOn_id) ?_)
    rintro t ⟨hl,hr⟩
    exact ⟨by linarith,by linarith⟩
  have hi := (he.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have ht : ∀ t ∈ spanR, 0 < (1+t)^(N-1) * w (1+t) := by
    rintro t ⟨hl,hr⟩
    exact mul_pos (pow_pos (by linarith) _) (hp _ ⟨by linarith,by linarith⟩)
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun t hh => (ht _ hh).le) hi).mpr
  have hv : 0 < volume spanR := isOpen_Ioo.measure_pos volume
    (nonempty_Ioo.mpr (by norm_num))
  exact hv.trans_le (measure_mono fun t hh => ⟨(ht t hh).ne',hh⟩)

lemma norm_weight (N : ℕ) : 0 < radialInt N (fun r => 1/r^2) := by
  apply radial_pos
  · exact continuousOn_const.div (continuousOn_id.pow _) fun t ht =>
      pow_ne_zero _ (show t ≠ 0 by linarith [ht.1])
  intro t ht
  have h₁ : 0 < t := by linarith [ht.1]
  positivity

end Corner.Harmonic
