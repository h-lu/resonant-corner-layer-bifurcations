module
public import Resonant.PulseChart.Reduction
public import Resonant.Control.Evaluation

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
open Pulse
variable {r₂ r₃ : Controls} {Ξ' : ℕ → Controls → ScalarChart N}

abbrev AtTime (B : Base N) (p : Pulses N) (A₀ : Past N)
    (Ξ : ℕ → Controls → ScalarChart N) (i : ℕ) (r : Controls) (T t : ℝ) :=
  Slice B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (Ξ i r).toRealChart (p.H i) p.L T t

def Initial (p : Pulses N) (d : Data N) (A₀ : Past N) (i : ℕ) (r s : Controls) :=
  A₀ i r = A₀ i s ∧ (p.earlier d r i).p = (p.earlier d s i).p

lemma initial (hf : Freeze v p d D U A₀ γ p₀ Ξ)
    (hr : Box r₀) (hs : Box r₁) (he : ∀ j < i, r₀ j = r₁ j) : Initial p d A₀ i r₀ r₁ := by
  refine ⟨(hf.2.1 i r₀ hr).2 _ hs he,?_⟩
  change d.p + FiniteMean.prefixMap p i r₀ = d.p + FiniteMean.prefixMap p i r₁
  rw [FiniteMean.prefix_same p he]

namespace Initial
variable (he : Initial p B.d A₀ i r₀ r₁)
include he

lemma shift (h : ℝ) :
    adjusted p B.d A₀ i r₀ h - (p.dataAt B.d r₀).p =
      adjusted p B.d A₀ i r₁ h - (p.dataAt B.d r₁).p := by
  rw [adjusted,adjusted,add_sub_cancel_left,add_sub_cancel_left,he.1,he.2]

lemma potential (t : ℝ) :
    potD B (p.dataAt B.d r₀) (adjusted p B.d A₀ i r₀) (p.H i) t =
      potD B (p.dataAt B.d r₁) (adjusted p B.d A₀ i r₁) (p.H i) t := by
  have h : (fun h => Corner.Z (p.dataAt B.d r₀) (adjusted p B.d A₀ i r₀) h) =
      (fun h => Corner.Z (p.dataAt B.d r₁) (adjusted p B.d A₀ i r₁) h) := by
    funext h x
    exact congrArg (fun a : ℝ => 2*a/h) (congrFun (he.shift h) x)
  simp only [potD,show Corner.Z (p.dataAt B.d r₀) (adjusted p B.d A₀ i r₀) =
    Corner.Z (p.dataAt B.d r₁) (adjusted p B.d A₀ i r₁) from h]

lemma mode {ψ : Field N} {b h : ℝ}
    (hm : Mode (p.dataAt B.d r₀) h (adjusted p B.d A₀ i r₀ h) b ψ) :
    Mode (p.dataAt B.d r₁) h (adjusted p B.d A₀ i r₁ h) b ψ := by
  refine ⟨hm.1,hm.2.1,fun x hx => ?_⟩
  have hx' := hm.2.2 x hx
  have hh := congrFun (he.shift h) x
  simp only [Pi.sub_apply] at hh
  simpa only [Corner.P,Lin,hh] using hx'

variable (hr : AtTime B p A₀ Ξ i r₀ T₀ t) (hs : AtTime B p A₀ Ξ i r₁ T₀ t)
include hr hs

lemma eigen : (Ξ i r₀).b t = (Ξ i r₁).b t := by
  by_contra h
  have hg := hs.gap _ ⟨_,he.mode hr.frame.2.2.1⟩ h
  linarith only [hr.center,hg,Real.rpow_pos_of_pos hr.pos p.L]

lemma vector : vecD B (Ξ i r₀).toRealChart t = vecD B (Ξ i r₁).toRealChart t := by
  have hz := hr.line_at.line.mode
  rw [he.potential,he.eigen hr hs] at hz
  refine (hs.line_at.line.mode.sign hz.fixed hz.unit).resolve_right ?_
  intro hn
  have hp := hr.positive
  rw [massD,hn] at hp
  simp only [moment,neg_mul_neg,map_neg,neg_apply] at hp
  exact (neg_pos.mp hp).not_ge hs.positive.le

lemma inverse :
    opD B (p.dataAt B.d r₀) (adjusted p B.d A₀ i r₀) (Ξ i r₀).toRealChart (p.H i) t =
    opD B (p.dataAt B.d r₁) (adjusted p B.d A₀ i r₁) (Ξ i r₁).toRealChart (p.H i) t := by
  rw [opD,opD,he.potential,he.eigen hr hs,he.vector hr hs]

end Initial


end Corner.PulseChart
