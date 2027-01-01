module
public import Resonant.PulseLine.Shift

@[expose] public noncomputable section
namespace Corner.PulseLine
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}

def precision (p : Pulses N) (i : ℕ) := p.H i ^ (3*(p.J+i))

structure Prepared (B : Base N) (v : Normal) (D : Set (E N)) (U V : Family N)
    (γ ρ : ℝ) (Y₀ : Set (Field N)) (p : Pulses N) (a d₀ J₂ : ℝ)
    (A₀ W₀ : Past N) (J : ℕ → ℕ) : Prop extends
    PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ where
  label : Label B.d D
  exponent : 0 < p.L
  picked : ∀ i, Threshold B D U V (p.H i) p.L γ (J i) (p.Ψ i) (precision p i)

theorem prepare (hv : Calibrated v) (hl : Label B.d D) (hne : D.Nonempty)
    (hu : Reference v B.d D U) (hm : Isolated B.d U H L γ 2)
    (hy : Corner.Near B.d B.d.p Y₀) (hr : ρ ∈ Ioo 0 B.d.r₀) :
    ∃ V a d₀ J₂ p A₀ W₀ J, ∃ I : ℕ → ℕ,
      StrictMono I ∧ p.H = H ∘ I ∧ p.L = L ∧
      Prepared B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J := by
  obtain ⟨V,a,d₀,J₂,χ₁,χ₂,hV,_,I₀,hI₀,ν,Ψ₀,hs,hpick⟩ :=
    PulsePrep.choose_stage hv B.ok hl hne hu hm hy hr
  obtain ⟨J,Y₁,hg⟩ := background (B := B) hv hl hu hV.ref hs
  obtain ⟨j,hj⟩ := hpick.exists
  let Q : Request N := fun i _ _ k => Threshold B D U V (H (I₀ k)) L γ (J k) (Ψ₀ k)
    (H (I₀ k) ^ (3*(j+i)))
  have hQ : Feasible B.d V j Q := by
    intro i _ _ _ _ _ _ _ _
    simpa only [Q,Function.comp_apply,Real.rpow_natCast] using!
      (threshold hV.ref hv hl hg (↑(3*(j+i))))
  obtain ⟨I,hi,p,A₀,W₀,hH,hL,hJ,_,_,hψ,hp,hq⟩ := hj Q hQ
  refine ⟨V,a,d₀,J₂,p,A₀,W₀,J ∘ I,I₀ ∘ I,hI₀.comp hi,hH,hL,hp,hl,hL.symm ▸ hs.pos,?_⟩
  intro i
  rw [precision,hJ,hH,hL,hψ]
  exact hq i

namespace Prepared
variable (q₀ : Prepared B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
include q₀

lemma terms : Terms p := by
  obtain ⟨_,_,h⟩ := q₀.built.2.2
  exact h.terms

lemma data (i : ℕ) (hu : Box r₀) :
    (∃ φ, Located B D V (base V W₀ i r₀) (p.H i) p.L γ (J i) (p.Ψ i) φ (precision p i)) ∧
    ∀ φ, Mode B.d (p.H i) (base V W₀ i r₀ (p.H i))
        (level B (base V W₀ i r₀) (J i) (p.H i)) φ →
      ∀ w, Test B D (p.H i) w → |response B (p.H i) w (sample B φ)| ≤ precision p i := by
  obtain ⟨_,hs,h⟩ := q₀.picked i
  exact h _ (at_base q₀.past q₀.terms (center_mem hs.reg.pos) hs.reg r₀)
    (remote q₀.past q₀.terms q₀.label hs.reg hu)

end Prepared


end Corner.PulseLine
