module
public import Resonant.PulseCoeff.Higher

@[expose] public noncomputable section
namespace Corner.PulseCoeff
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
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z X₁ : ℝ → X B} {G₁ : ℝ → Field N}

open PulseLine

structure Selected (B : Base N) (v : Normal) (D : Set (E N)) (U V : Family N)
    (γ ρ : ℝ) (Y₀ : Set (Field N)) (p : Pulses N) (a d₀ J₂ : ℝ)
    (A₀ W₀ : Past N) (J : ℕ → ℕ) : Prop extends
    PulseLine.Prepared B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J where
  window : ∀ i, Window B.d (W₀ i) i (p.H i)

theorem prepare (hv : Calibrated v) (hl : Label B.d D) (hne : D.Nonempty)
    (hu : Reference v B.d D U) (hm : Isolated B.d U H L γ 2)
    (hy : Corner.Near B.d B.d.p Y₀) (hr : ρ ∈ Ioo 0 B.d.r₀) :
    ∃ V a d₀ J₂ p A₀ W₀ J, ∃ I : ℕ → ℕ,
      StrictMono I ∧ p.H = H ∘ I ∧ p.L = L ∧
      Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J := by
  obtain ⟨V,a,d₀,J₂,χ₁,χ₂,hV,_,I₀,hI₀,ν,Ψ₀,hs,hpick⟩ :=
    PulsePrep.choose_stage hv B.ok hl hne hu hm hy hr
  obtain ⟨J,Y₁,hg⟩ := background (B := B) hv hl hu hV.ref hs
  obtain ⟨j,hj⟩ := hpick.exists
  let Q : Request N := fun i P W k => (Expansion B.d.closed 0 (held P) → Window B.d W i (H (I₀ k))) ∧
    Threshold B D U V (H (I₀ k)) L γ (J k) (Ψ₀ k)
    (H (I₀ k) ^ (3*(j+i)))
  have hQ : Feasible B.d V j Q := by
    intro i P _ a₁ _ b₁ _ _ D₀
    apply Eventually.and
    · by_cases hp : Expansion B.d.closed 0 (held P)
      · have hH : Down (H ∘ I₀) := hs.down
        exact ((center_limit hH).eventually (window (control D₀ hp _) i)).mono fun _ he _ => he
      · exact Eventually.of_forall fun _ he => (hp he).elim
    simpa only [Q,Function.comp_apply,Real.rpow_natCast] using!
      (threshold hV.ref hv hl hg (↑(3*(j+i))))
  obtain ⟨I,hi,p,A₀,W₀,hH,hL,hJ,_,_,hψ,hp,hq⟩ := hj Q hQ
  have h₀ : PulseLine.Prepared B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ (J ∘ I) := by
    refine ⟨hp,hl,hL.symm ▸ hs.pos,?_⟩
    intro i
    rw [precision,hJ,hH,hL,hψ]
    exact (hq i).2
  refine ⟨V,a,d₀,J₂,p,A₀,W₀,J ∘ I,I₀ ∘ I,hI₀.comp hi,hH,hL,h₀,fun i => ?_⟩
  rw [hH]
  exact (hq i).1 (prefix_bound B.ok h₀.terms i)



end Corner.PulseCoeff
