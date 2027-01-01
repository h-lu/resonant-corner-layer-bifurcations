module
public import Resonant.Inner.Bounds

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

/-- All controls on the pulse cube use the same power threshold. -/
structure Screen (p : Pulses N) (d : Data N) (D : Set (E N)) (A₀ : Past N)
    (b : ℝ) (M : ℕ) (K : ℝ) : Prop where
  down : Down p.H
  pos : 0 < K
  into : ∀ᶠ z in short p.H, ∀ r, Box r →
    Includes (p.dataAt d r) D (adjusted p d A₀ z.1 r) b M
      (timeH (p.H z.1) z.2) (timeH (p.H z.1) z.2 * p.H z.1^K)
  out : ∀ P : ℝ, ∀ᶠ z in short p.H, ∀ r, Box r →
    Constrains (p.dataAt d r) D (adjusted p d A₀ z.1 r) b M
      (timeH (p.H z.1) z.2) (timeH (p.H z.1) z.2 * p.H z.1^P)

lemma restrict_controls {Q : ℕ → Controls → ℝ → Prop}
    (hh : Down p.H)
    (hq : ∀ᶠ z in (narrow (indexed hh ControlLine)).l, Q z.1.1 (alongControl z.1.2 0) z.2) :
    ∀ᶠ z in short p.H, ∀ r, Box r → Q z.1 r z.2 := by
  filter_upwards [short_all (Q := fun i j t => Q i (alongControl j 0) t) hh hq] with z h r hr
  simpa only [alongControl,Corner.move,zero_smul,add_zero] using h (⟨r,hr⟩,⟨0,Pulse.zero⟩)

lemma pulse_screen (hd : Geometry d) (hf : PulseFamily d D U γ ρ Y p)
    (hw : PulseWindows p d D A₀ Ξ a d₀ J₂ γ p₀ b T M) :
    ∃ K, Screen p d D A₀ b M K := by
  obtain ⟨r,_,ε,_,hv,_,_,_,_,hr,_,_,_,_,_,_,hs⟩ := hw
  have hh : Down p.H := hv.1
  let B : Base N := ⟨d,hd⟩
  have h := Separation.paths (B := B) hh hv.2.2.1 hr
  have hs' : ∀ᶠ z in short p.H, ∀ u, Box u →
      ExactSlice (p.dataAt d u) D b M 0 (timeH (p.H z.1) z.2)
        (fun x => x^2 = -(Ξ z.1 u).m z.2) ((Ξ z.1 u).u z.2) := by
    filter_upwards [short_power hh r] with z hz u hu
    obtain ⟨_,_,hb⟩ := ((hs z.1).2 u hu).1.1
    exact (hb.2.1 _ hz).2.2.1
  obtain ⟨K,hk,hc⟩ := all_captured h
  refine ⟨K,hh,hk,?_,fun P => ?_⟩
  · have hc' := restrict_controls (Q := fun i u t => Geometry (p.dataAt d u) →
      Captures (p.dataAt d u) (adjusted p d A₀ i u) (Ξ i u).toRealChart (p.H i) t
        (timeH (p.H i) t * p.H i^K)) hh hc
    filter_upwards [hs',hc'] with z hz ht u hu
    have hg := Means.mean_geometry hd (hf.2.2.1 _ hu).1
    exact include_if hg (ht u hu hg) (hz u hu)
  have ha : ∀ᶠ z in short p.H, ∀ u, Box u →
      AllSmall (p.dataAt d u) (adjusted p d A₀ z.1 u) (Ξ z.1 u).toRealChart
        (p.H z.1) z.2 (p.H z.1^P) := by
    apply restrict_controls (Q := fun i u t => AllSmall (p.dataAt d u) (adjusted p d A₀ i u)
      (Ξ i u).toRealChart (p.H i) t (p.H i^P)) hh
    apply narrow_iff.mpr
    filter_upwards [all_small h P] with W hW
    exact boxes_iff.mpr (hW.mono fun _ hi t ht => hi t (abs_le.mp ht))
  filter_upwards [hs',ha] with z hz ht u hu
  exact constrain_if (ht u hu) (hz u hu)

end Corner.Inner
