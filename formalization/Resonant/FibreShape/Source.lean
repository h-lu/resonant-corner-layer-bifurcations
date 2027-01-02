module
public import Resonant.FibreShape.Multiplier
public import Resonant.PoleSource.Envelope
public import Resonant.PoleSource.Waves
public import Resonant.PoleSource.Source

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.PoleSource.Envelope
namespace Corner.PoleSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
open ShapeSpeed (path)
open PolePath
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Strip (Plane)

def axial_envelope (G : AxialBlock v P) (n m : ℕ) (z w : ℝ) (q : Plane) :=
  demodulate n (ShapeFrame.axial_waves G q.1 q.2 n m) z w - (v.φ z : ℂ)

def axial_error (G : AxialBlock v P) (ρ h : ℝ) (n m k l : ℕ) : Wave := fun z w =>
  iteratedDeriv k (fun t => iteratedDeriv l (fun u =>
    axial_envelope G n m z w (ρ*Real.exp u,h*Real.exp t)) 0) 0

def AxialSmooth (G : AxialBlock v P) (ρ h : ℝ) (n m : ℕ) :=
  ∀ z w, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
    ShapeFrame.axial_waves G p.1 p.2.1 n m p.2.2.1 p.2.2.2) (ρ,h,z,w)

lemma axial_gradient (hs : AxialSmooth G ρ h n m) (z w : ℝ) (τ : Bool) :
    DifferentiableAt ℝ (fun t => axial_envelope G n m z w (path τ (ρ,h) t)) 0 := by
  have hp := (ShapeSpeed.smooth_path τ (ρ,h)).differentiable (by simp) 0
  have he := hp.fst.prodMk (hp.snd.prodMk (differentiableAt_const (z,w)))
  have hd := (hs z w).differentiableAt (by simp)
  have hh := hd
  rw [show (ρ,h,z,w) = ((path τ (ρ,h) 0).1,(path τ (ρ,h) 0).2,z,w) by simp] at hh
  have hu := hh.comp 0 he
  exact (hu.const_mul (phase (-(n*w)))).sub_const _

lemma axial_controlled (hs : AxialSmooth G ρ h n m)
    (h₀ : WaveError (axial_error G ρ h n m 0 0) 0 0 (A*h/r))
    (h₁ : WaveError (axial_error G ρ h n m 0 1) 0 0 (B*h/r))
    (h₂ : WaveError (axial_error G ρ h n m 1 0) 0 0 (C*h/r))
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hr : h/r ≤ 1) (z w : ℝ) :
    Control (axial_envelope G n m z w) (ρ,h) (A+B+C) := by
  constructor
  · have he := value h₀ ha hr z w
    simp only [axial_error,iteratedDeriv_zero,Real.exp_zero,mul_one] at he
    exact he.trans (by linarith)
  intro τ
  refine ⟨_,(axial_gradient hs z w τ).hasDerivAt,?_⟩
  cases τ
  · have he := value h₁ hb hr z w
    simp only [axial_error,iteratedDeriv_zero,iteratedDeriv_one,Real.exp_zero,mul_one] at he
    exact he.trans (by linarith)
  have he := value h₂ hc hr z w
  simp only [axial_error,iteratedDeriv_zero,iteratedDeriv_one,Real.exp_zero,mul_one] at he
  exact he.trans (by linarith)
end Corner.PoleSource

-- Fibre-weighted version of Resonant.PoleSource.Waves
namespace Corner.PoleSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open ShapeSpeed (path)
open PolePath
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Strip (Plane)
open Meridian
open ShapeFrame (axial_waves)
include H₀

lemma axial_uniform :
    ∃ C > 0, ∀ᶠ i in R.l, ∀ r ∈ uIcc x (Y i), ∀ h ∈ uIcc (R.h i) (T i),
      PairFrame v (G.Y r) (G.levels r) h (N i) (D i) (axial_waves G r h (N i) (D i)) ∧
      ∀ z w, Control (axial_envelope G (N i) (D i) z w) (r,h) C := by
  obtain ⟨c,hc,_,_,ε,hε,_,hs,_,_,_,hb⟩ := ShapeExpansion.axial_bounds G K
    (axial_domain H₀).compact (axial_inside H₀)
  obtain ⟨A,hA,ha⟩ := hb 0 0 0 0
  obtain ⟨B,hB,hb'⟩ := hb 0 0 0 1
  obtain ⟨C,hC,hd⟩ := hb 0 0 1 0
  refine ⟨A+B+C,by positivity,?_⟩
  filter_upwards [axial_small H₀ ha,axial_small H₀ hb',axial_small H₀ hd,axial_window H₀ hc,
    axial_small H₀ (Ioo_mem_nhdsGT hε)] with i h₀ h₁ h₂ he ht r hr h hh
  obtain ⟨hk,_,hl,hn,hv⟩ := he r hr h hh
  obtain ⟨hf,hg⟩ := (hs _ hk _ (ht _ hh)).2 _ _ hl hn
  exact ⟨hf,axial_controlled (G := G) (n := N i) (m := D i) hg
    (h₀ _ hh _ hk _ _ hl hn) (h₁ _ hh _ hk _ _ hl hn) (h₂ _ hh _ hk _ _ hl hn)
    hA hB hC hv⟩
omit H₀
include H₀

lemma axial_waves_pair :
    ∃ A > 0, ∀ᶠ i in R.l,
      let u := axial_waves G x (R.h i) (N i) (D i)
      let w := axial_waves G (Y i) (T i) (N i) (D i)
      Unit u ∧ Unit w ∧ ∀ z a, Pair (u z a) (w z a) (Y i-x) A := by
  obtain ⟨C,hC,hc⟩ := axial_uniform H₀
  obtain ⟨A,hA,ha⟩ := axial_compare (Φ := fun i => axial_envelope G (N i) (D i)) H₀ hC
    (hc.mono fun _ hi r hr h hh => (hi r hr h hh).2)
  obtain ⟨B,hB,hb⟩ := fast (axial_rapid G.cal.smooth G.cal.tail) 0
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hc,ha] with i hi he
  refine ⟨unit_of_frame (hi _ left_mem_uIcc _ left_mem_uIcc).1,
    unit_of_frame (hi _ right_mem_uIcc _ right_mem_uIcc).1,fun z a => ?_⟩
  have hv := hb z a
  rw [pow_zero,one_mul] at hv
  exact restore (Orbit.phase_norm (-(N i*a))) (he z a) hv
end Corner.PoleSource

-- Fibre-weighted version of Resonant.PoleSource.Source
namespace Corner.PoleSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (AxialBlock)
open Away (Regime)
variable {P : Revolution} {G : AxialBlock v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (AxialDouble AxialPoint AxialLocal)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : AxialDouble G K x R N D s σ Y T)
open ShapeSpeed (path)
open PolePath
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Strip (Plane)
open Meridian
open Carrier (mult factors product_norm)
open SlowSource (axial_rhs partner)
variable {M' : Cylinder} {u w : Wave}

def axial_force (G : AxialBlock v P) (τ : Bool) (x h : ℝ) (n m : ℕ) :=
  axial_rhs τ (G.Y x) h (ShapeFrame.axial_waves G x h n m)
include H₀

lemma axial_allowed : ∀ᶠ i in R.l, Quartic.Allowed v (G.Y x) (R.h i) (D i) ∧
    Quartic.Allowed v (G.Y (Y i)) (T i) (D i) := by
  obtain ⟨_,_,_,_,he⟩ := H₀.graph
  exact he.mono fun _ hi => ⟨hi.2.1.allowed,hi.2.2.allowed⟩

theorem axial_sources :
    ∃ C > 0, ∀ᶠ i in R.l, ∀ τ, Sources
      (axial_force G τ x (R.h i) (N i) (D i))
      (axial_force G τ (Y i) (T i) (N i) (D i)) (Y i-x) C := by
  obtain ⟨A,hA,ha⟩ := axial_multiplier_pair H₀
  obtain ⟨B,hB,hb⟩ := axial_waves_pair H₀
  refine ⟨3*A*B,by positivity,?_⟩
  filter_upwards [ha,hb,axial_allowed H₀] with i hm hf he τ
  obtain ⟨hu,hw,hf⟩ := hf
  have hi := he.1.valid
  have hj := he.2.valid
  have h₁ := axial_bound τ hi hu (fun z x => (hm z x).left) (fun z x => (hf z x).left)
  have h₂ := axial_bound τ hj hw (fun z x => (hm z x).right) (fun z x => (hf z x).right)
  have ht : A*B ≤ 3*A*B := by nlinarith
  exact ⟨h₁.1,h₂.1,h₁.2.trans ht,h₂.2.trans ht,axial_source_diff τ hi hj hu hw hm hf⟩
end Corner.PoleSource
