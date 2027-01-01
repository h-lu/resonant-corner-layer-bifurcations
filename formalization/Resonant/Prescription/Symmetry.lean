module
public import Resonant.Prescription.Center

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

lemma horizontal (G : ℝ × ℝ → ℝ) (hg : DifferentiableAt ℝ G (b,0))
    (h₀ : ∀ᶠ t in 𝓝 b, G (t,0) = 0)
    (hw : DifferentiableAt ℝ w b) (hz : w b = 0) :
    HasDerivAt (fun t => (G (t,w t) + G (t,-w t))/2) 0 b := by
  let L := fderiv ℝ G (b,0)
  have h (f : Line) (hf : DifferentiableAt ℝ f b) (hx : f b = 0) :
      HasDerivAt (fun t => G (t,f t)) (L (1,deriv f b)) b := by
    have hd : HasFDerivAt G L (b,f b) := by rw [hx]; exact hg.hasFDerivAt
    exact hd.comp_hasDerivAt b ((hasDerivAt_id' b).prodMk hf.hasDerivAt)
  have he : L (1,0) = 0 := (hg.hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_id' b).prodMk (hasDerivAt_const b (0:ℝ)))).unique
      ((hasDerivAt_const b (0:ℝ)).congr_of_eventuallyEq h₀)
  have hd := ((h w hw hz).add (h (-w) hw.neg (by simp [hz]))).div_const 2
  rw [hw.hasDerivAt.neg.deriv,← map_add,show ((1:ℝ),deriv w b)+(1,-deriv w b) = (1,0)+(1,0) by
    ext <;> simp,map_add,he,zero_add,zero_div] at hd
  exact hd

lemma mid_horizontal (hb : |b| < r) (hr : ∀ t : ℝ, |t| ≤ r → Readout χ F R t)
    (hw : DifferentiableAt ℝ w b) (hz : w b = 0)
    (he : ∀ t : ℝ, |t| ≤ r → w t ^ 2 = -χ.m t) :
    HasDerivAt (mid R F χ.m) 0 b := by
  let G : ℝ × ℝ → ℝ := fun z => (F z.1 z.2).re
  have hv := hr b hb.le
  have hs : ContDiffAt ℝ ∞ G (b,0) :=
    Complex.reCLM.contDiff.contDiffAt.comp _
      ((hv.smooth ((0:ℝ):ℂ) (by simpa using hv.pos)).comp (f := fun z : ℝ × ℝ => (z.1,(z.2:ℂ))) (b,0)
        (contDiffAt_fst.prodMk (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd)))
  have ht : ∀ᶠ t in 𝓝 b, |t| ≤ r := continuousAt_id.abs.eventually (Iic_mem_nhds hb)
  have h₀ : ∀ᶠ t in 𝓝 b, G (t,0) = 0 := ht.mono fun t ht => by
    simp [G,(hr t ht).disk.2.1]
  apply (horizontal G (hs.differentiableAt (by simp)) h₀ hw hz).congr_of_eventuallyEq
  filter_upwards [ht] with t ht
  have h := hr t ht
  have h' := he t ht
  have hm := h.magnitude h'
  simp only [G,h.average h',h.real _ hm,h.real (-w t) (by simpa only [abs_neg]),
    Complex.ofReal_re]

end Corner.Prescription
