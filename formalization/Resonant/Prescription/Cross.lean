module
public import Resonant.Prescription.Apart
public import Resonant.Branches.Crossing

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}


variable {F : ℝ → ℂ → ℂ}

theorem Scale.crossing (h : Scale χ r a c 0 δ ε) (hd : Geometry d)
    (hr : ∀ t : ℝ, |t| ≤ r → Readout χ F R t)
    (he : Embeds d {z | |z.1| ≤ r ∧ z.2^2 = -χ.m z.1} χ.u) :
    Crossing d (chart χ F R c 0 δ) (c*δ) := by
  have hb := h.schedule.center_lt
  have hy (t : ℝ) : root c 0 δ t (t-c*δ) := by simp [root,rad]
  constructor
  · obtain ⟨s,hs,hs'⟩ := exists_between hb
    have hh : ∀ᶠ t in 𝓝 (c*δ), |t| ≤ s :=
      continuousAt_id.abs.eventually (Iic_mem_nhds hs)
    refine transverse (B := ⟨d,hd⟩) (Y := fun t => t-c*δ) (Z := fun t => c*δ-t)
      (h.embeds (F := F) (R := R) hs' he) (hh.mono fun t ht => ⟨⟨ht,hy t⟩,by fun_prop⟩)
      (hh.mono fun t ht => ⟨⟨ht,?_⟩,by fun_prop⟩) rfl ?_
    · simp only [root,rad]; ring
    rw [((hasDerivAt_id' _).sub_const _).deriv,((hasDerivAt_id' _).const_sub _).deriv]
    norm_num
  intro σ _
  have hm := mid_horizontal (w := fun t => multiplier χ c 0 δ t * (t-c*δ)) hb hr
    (((h.smooth hb.le).differentiableAt (by simp)).mul (by fun_prop))
    (by simp) (fun t ht => (h.root_iff ht).mpr (hy t))
  have hs := (((h.fact.smooth _ hb.le).sqrt (h.pos hb.le).ne').differentiableAt
    (by simp)).hasDerivAt.const_mul 2
  have hv := hm.add (hs.mul (((hasDerivAt_id' (c*δ)).sub_const (c*δ)).const_mul σ))
  convert hv using 1
  · rfl
  simp only [chart,coefficient,sub_self,mul_zero,zero_add]
  ring

end Corner.Prescription
