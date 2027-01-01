module
public import Resonant.Motion.Selector
public import Resonant.Reference.LogOne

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


def Witness (v : Normal) (M : Cylinder) (L : Levels) (h : ℝ) (n m : ℕ) (s : Bool) :=
  DifferentiableAt ℝ (fun t => L t n m s) h ∧ ∃ f, CMode v M h m (L h n m s) f ∧
    logD 1 (fun t => L t n m s) h = logD 1 (fun t => (cylinderForm v M t m f f).re) h

lemma witness (hv : Calibrated v) (H : OpTime.Interval v M L ε) (hh : h ∈ Ioo 0 ε)
    {σ : Bool} (hg : DifferentiableAt ℝ (fun t => L t n m σ) h) :
    Witness v M L h n m σ := by
  have hi := isOpen_Ioo.eventually_mem hh
  obtain ⟨f,hf,hd⟩ := selector hv (hi.mono H.valid) (hi.mono fun t ht => H.labels t ht n m σ)
    hg.hasDerivAt
  exact ⟨hg,f,hf,by rw [RefBuild.log_one hg,RefBuild.log_one hd.differentiableAt,hd.deriv]⟩

theorem simultaneous (hv : Calibrated v) (H : OpTime.Interval v M L ε) :
    ∀ᵐ h ∂volume.restrict (Ioo 0 ε), ∀ n m s, Witness v M L h n m s := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,H.ae hv] with h hh he n m s
  exact witness hv H hh (he n m s)

theorem rates (hv : Calibrated v) (H : OpTime.Interval v M L ε)
    (hb : ∀ h ∈ Ioo 0 ε, ∀ n m, NearEnergy v M L c h n m →
      ∀ s f, CMode v M h m (L h n m s) f →
      |logD 1 (fun t => (cylinderForm v M t m f f).re) h -
          2*((meridianK M h n)^2 + (h*m)^2)| ≤ C * (if M.toroidal then h^2 else h)) :
    ∀ᵐ h ∂volume.restrict (Ioo 0 ε), ∀ n m, NearEnergy v M L c h n m →
      ∀ s, WaveSpeed M L h C n m s := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,simultaneous hv H]
    with h hh he n m hn s
  obtain ⟨hd,f,hf,hr⟩ := he n m s
  exact ⟨hd,by rw [hr]; exact hb h hh n m hn s f hf⟩


end Corner.Motion
