module
public import Resonant.Motion.Identity

@[expose] public noncomputable section
namespace Corner.Motion
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Rayleigh
variable {F : ℝ → Op S} {g : Line} {l : Ultrafilter ℝ} {W : ℝ → graph S.A}


open Strip

lemma energy_form (hs : S.L.potential = v.lower) (hd : Valid M h)
    {f : Wave} (hr : Represents u (waveJet f)) (m : ℕ) :
    energy (operator S M h m) u = period * (cylinderForm v M h m f f).re := by
  rw [energy,← hd.form hs m hr hr,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,cylinderForm]

lemma form_deriv (hs : S.L.potential = v.lower) (hd : ∀ᶠ t in 𝓝 h, Valid M t)
    {f : Wave} (hr : Represents u (waveJet f))
    (he : HasDerivAt (fun t => energy (operator S M t m) u) (period * a) h) :
    HasDerivAt (fun t => (cylinderForm v M t m f f).re) a h := by
  have hp := Meridian.positive.ne'
  have ht := he.div_const period
  rw [mul_div_cancel_left₀ _ hp] at ht
  apply ht.congr_of_eventuallyEq
  filter_upwards [hd] with t ht
  rw [energy_form hs ht hr,mul_div_cancel_left₀ _ hp]

theorem selector (hv : Calibrated v) (hd : ∀ᶠ t in 𝓝 h, OpTime.Regular M t)
    (ho : ∀ᶠ t in 𝓝 h, COrdered v M t m n (g t)) (hg : HasDerivAt g a h) :
    ∃ f, CMode v M h m (g h) f ∧
      HasDerivAt (fun t => (cylinderForm v M t m f f).re) a h := by
  obtain ⟨S,hs⟩ := scale hv.1
  have hf := OpTime.smooth hd S m
  obtain ⟨T,ht⟩ := slopes hf
  have hb := hd.self_of_nhds.toValid.bound S
  obtain ⟨u,hn,hu,he⟩ := slope_vector (P := hb.problem m) rfl hf.continuousAt ht hg
    ((hd.and ho).mono fun t h => unit (OpTime.ordered hs h.1.toValid h.2))
  have hz : u ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  obtain ⟨f,hf',hr⟩ := (hb.data hs m).of_nonzero (Orbit.regular hb m) hu hz
  have hp := energy_deriv ht (normalize S u)
  rw [normalized hz he] at hp
  exact ⟨f,hf',form_deriv hs (hd.mono fun _ hx => hx.toValid) hr hp⟩


end Corner.Motion
