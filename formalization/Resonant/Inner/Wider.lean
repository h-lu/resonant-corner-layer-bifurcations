module
public import Resonant.Inner.Flat
public import Resonant.Inner.Spectrum

@[expose] public noncomputable section
namespace Corner.Inner
open Set Filter Topology Metric
open scoped Classical NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory TopologicalSpace Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Prescription
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {g φ : Field N} {χ : RealChart N} {M m i j k : ℕ}
  {H L T K P a b c r t h s γ p₀ d₀ J₂ β θ C ε ρ : ℝ} {ι : Type} {R : Regime ι}
  {p : Pulses N} {A₀ : Past N} {Ξ : ℕ → Controls → ScalarChart N}
  {W : Refs N} {Y : Set (Field N)} {w : Windows} {u : Code → Controls}
  {I J : ℕ → ℕ} {F : Code → ℕ → Chart N} {G : Code → Field N}

theorem wider (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty)
    (hr : ρ < d.r₀) (hf : PulseFamily d D U γ ρ Y p)
    (hm : FrozenMatch v p d D A₀) (hw : PulseWindows p d D A₀ Ξ a d₀ J₂ γ p₀ b T M)
    (q : Prescription.Selected d D U p a b M w J I u F) :
    WiderClasses v d D w (meanMap p d u) F I := by
  obtain ⟨hc,_,_,_,W,_,_,_,_,hW,hrec,hs,hfrozen⟩ := hm
  obtain ⟨K,hk⟩ := pulse_screen hd hf hw
  have h := compare hk (matched hk.down hfrozen)
  refine ⟨K+1,h.pos,fun m θ ho ht => ⟨fun c hc' => exclude q (h.enter hrec ho ht hc'),
    fun C _ => ?_⟩⟩
  filter_upwards [h.leave hrec ho,eventually_gt_atTop 0] with c h₁ h₂
  have h₃ := h.enter hrec ho ht h₂
  have hn := near_layers h q.diagram.1 q.mono q.scales h₃ C
  refine ⟨counts q h₃ h₁ C,flat hv hl q.diagram.1 ?_ q.box hn,
    spectra hd hl hne hr hf hs q.diagram.1 q.box hn⟩
  intro r h
  have hi : p.dataAt d r ∈ cubeData p d := ⟨r,h,rfl⟩
  exact ⟨(hc.1 _ hi).1,(hW.1.2.1 _ hi D hl).1⟩

theorem from_pulses {H₀ : ℕ → ℝ}
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty)
    (hU : Reference v d D U) (hL : 0 < L) (hγ : 0 < γ) (hr : ρ < d.r₀)
    (hp : PulseReduction v d D U H₀ L γ ρ Y) :
    ∃ a s n, ControlData v d D U H₀ L ρ Y a s n := by
  obtain ⟨p,s,hs,hh,rfl,hf,a,d₀,J₂,p₀,ha,_,_,_,A₀,Ξ,_,hm,_,M,_,b,T,_,_,_,hw,_⟩ := hp
  obtain ⟨w,J,I,u,F,q⟩ := selected hv hd hl hne hU hr hf hL hγ hm ha hw
  exact ⟨a,s ∘ J,I,q.control_data hv hd hl hs hh hf ha (wider hv hd hl hne hr hf hm hw q)⟩

end Corner.Inner
