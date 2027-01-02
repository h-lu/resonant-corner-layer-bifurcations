module
public import Resonant.PulseChart.Inner

@[expose] public noncomputable section
namespace Corner.PulseChart
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
variable {κ β θ q P Q : ℝ} {hh : Down p.H}
open Corner.Separation

lemma graphs (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh) (hb : 0 < β) :
    Tail.Graphs p B.d A₀ (finish B p A₀ Ξ κ) θ q := by
  refine ⟨β,hb,level B p A₀ Ξ κ,spectrum hw,?_⟩
  filter_upwards [(spectrum hw).1] with i hi r hr
  have hg := (hi (⟨r,hr⟩,⟨r,hr⟩)).self_of_nhds.2
  simpa only [pulsePath,alongControl,FiniteMean.move_zero] using hg

lemma interval (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh) :
    Control.Interval hh q (fun i r => (finish B p A₀ Ξ κ i r).s) :=
  fun n => (hw.params κ n).map ScalarModel.scale_reg hw.origin

lemma bound {F : ℕ → Controls → Line} (ha : Control.Interval hh q F) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ t ∈ timeBox (p.H i) q,
      Bound (fun r => iteratedDeriv n (F i r) t) (C*p.H i^(-C)) := by
  obtain ⟨C,hC,he⟩ := ha.first n
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with i hi t ht r hr
  constructor
  · obtain ⟨v,hv,h⟩ := hi r r hr hr
    simpa only [FiniteMean.move_zero] using (h _ ht).1
  intro u hu
  obtain ⟨v,hv,h⟩ := hi r u hr hu
  exact ⟨v t,hv.1 _ ht,(h _ ht).2⟩

lemma scale (hw : Minimum.Fits B p A₀ Ξ γ κ θ q β hh) :
    Target.ScaleBounds p (finish B p A₀ Ξ κ) q := by
  intro l
  obtain ⟨C,hC,he⟩ := bound (interval hw) l
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with i hi t ht
  exact Bound.real.mp (hi t (abs_le.mp
    (ht.trans (half_le_self (Real.rpow_nonneg (hh.1 i).le _)))))

lemma inverse (ch : Charts B p A₀ Ξ γ T₀ pwr) (hh : Down p.H) :
    Control.Poly p.H (fun i r => ((Ξ i r).M₃ B.d 0)⁻¹) := by
  refine (Minimum.inv_mass_track ch hh).start.congr ?_
  filter_upwards [ch.slices hh] with i hi r u hr hu
  filter_upwards [hi r u hr hu] with a ha
  exact congrArg Inv.inv (show massD B (Ξ i (move r u a)).toRealChart 0 =
    (Ξ i (move r u a)).M₃ B.d 0 from ha.mass_eq).symm


end Corner.PulseChart
