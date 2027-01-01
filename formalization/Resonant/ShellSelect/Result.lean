module
public import Resonant.ShellSelect.Assembly

@[expose] public noncomputable section
namespace Corner.ShellSelect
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
open Pulse
variable {r₂ r₃ : Controls} {Ξ' : ℕ → Controls → ScalarChart N}
variable {I : ℕ → ℕ} {m₀ : ℕ} {b₀' : ℝ}
open PulseChart ShellUpper

theorem responses (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty)
    (hu : Reference v d D U) (hm : Isolated d U H L γ 2)
    (hy : Corner.Near d d.p Y₀) (hr : ρ ∈ Ioo 0 d.r₀) (ht : IsPreconnected d.surface) :
    Chosen v d D U H L ρ Y₀ := by
  let B : Base N := ⟨d,hd⟩
  obtain ⟨V,a,d₀,J₂,p,A₀,W₀,J,I,hi,hH,he,q₀⟩ :=
    PulseCoeff.prepare (B := B) hv hl hne hu hm hy hr
  have hb := PulsePool.construct hv hd hl p U γ ρ Y₀ hr.2 q₀.built.2.1 q₀.terms
  have hγ := hm.2.2.1
  have hz := PulseMixed.matching q₀ hv hu hγ hr.2
    (PulseRefs.compact hv hd hl hr.2 q₀.built.2.1 q₀.terms hb)
  have ht' := fun {m : ℕ} (he : 2 ≤ m) => ShellUpper.uniform hv hd ht q₀.terms hb he
  obtain ⟨K,hk⟩ := (PulseReal.supported q₀ hv hu hγ).exists
  obtain ⟨T,hT⟩ := hk.exists
  obtain ⟨pwr,hp,hb⟩ := ((eventually_gt_atTop 0).and hT).exists
  obtain ⟨P,ch,hf⟩ := (PulseJets.frozen q₀ hv hu hγ hr.2 hp hb).exists
  exact assemble (B := B) q₀.toStage hv q₀.label hne hu q₀.exponent hγ hr.2 @ht' hi hH he hf hz ch

end Corner.ShellSelect
