module
public import Resonant.PulsePanel.Patch

@[expose] public noncomputable section
namespace Corner.PulsePanel
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up ParamTrace
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
open PulseInput
variable {Z Z' f₀' g₀' : ι → X B} {γ₀ : ℝ} {flat : Bool}

open PulseTrack Corner.Germ
variable {δ₀ : ℝ} {ξ : ℝ × ℝ}

variable {X₀ : ι → ℝ}

open PulseWindow
variable {w₀ : (ℝ × ℝ) × ℝ}

open PulseBox
variable {s₁ : ℝ × ℝ} {u₀ : (ℝ × ℝ) × ℝ}

open PulsePanel
variable {P₀ : Patch B V W₀ p A₀ J γ K T pwr i j₀}
  {W₁ : ℝ × ℝ → Field N} {Φ₀ : Family N}


def Around (P : Patch B V W₀ p A₀ J γ K T pwr i j₀) (a : ℝ) :=
  (∀ t ∈ timeBox (p.H i) pwr, (t,a) ∈ P.P) ∧
  ∀ t ∈ timeBox (p.H i) pwr, ∀ x ∈ timeBox (p.H i) (T+1), ((t,a),x) ∈ P.Q

lemma tube {M : Type} [TopologicalSpace M] {S : Set M} {A : Set (ℝ × M)}
    (hk : IsCompact S) (ho : IsOpen A) (he : ∀ x ∈ S, ((0:ℝ),x) ∈ A) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ S, (a,x) ∈ A := by
  have ht : ({0} : Set ℝ) ×ˢ S ⊆ A := by
    rintro ⟨a,x⟩ ⟨h,hx⟩
    obtain rfl : a = 0 := h
    exact he x hx
  obtain ⟨U,V,hU,_,hu,hv,hg⟩ := generalized_tube_lemma isCompact_singleton hk ho ht
  exact (hU.eventually_mem (hu (mem_singleton _))).mono fun a ha x hx =>
    hg (show (a,x) ∈ U ×ˢ V from ⟨ha,hv hx⟩)

lemma Patch.around (P : Patch B V W₀ p A₀ J γ K T pwr i j₀) :
    ∀ᶠ a in 𝓝 (0:ℝ), Around P a := by
  have hl := tube (S := timeBox (p.H i) pwr) isCompact_Icc
    (P.P.isOpen.preimage (continuous_swap (X := ℝ) (Y := ℝ)))
    (fun t ht => P.left (show (t,(0:ℝ)) ∈ spine (p.H i) pwr from ⟨ht,rfl⟩))
  let f := fun y : ℝ × ℝ × ℝ => ((y.2.1,y.1),y.2.2)
  have hc : Continuous f := by unfold f; fun_prop
  have hr := tube (S := timeBox (p.H i) pwr ×ˢ timeBox (p.H i) (T+1))
    (isCompact_Icc.prod isCompact_Icc) (P.Q.isOpen.preimage hc)
    (fun z hz => P.right (show ((z.1,(0:ℝ)),z.2) ∈ block (p.H i) pwr T from
      ⟨⟨hz.1,rfl⟩,hz.2⟩))
  exact (hl.and hr).mono fun _ h => ⟨h.1,fun t ht x hx => h.2 (t,x) ⟨ht,hx⟩⟩

/-- Single-valued representatives for the actual controls. -/
abbrev Sections (N : ℕ) := Family N × (ℝ × ℝ → Field N)

def Matches (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (K T pwr : ℝ) (i : ℕ) (r : Controls) (G : Sections N) :=
  ∀ t ∈ timeBox (p.H i) pwr,
    Realizes B (G.1 t) (atTime B V W₀ p A₀ J i r t).vec ∧
    (∀ y ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry G.1) (t,y)) ∧
    ∀ x ∈ timeBox (p.H i) (T+1), ∀ᶠ y in 𝓝 x,
      Realizes B (G.2 (t,y)) ((atTime B V W₀ p A₀ J i r t).profile (p.H i^K) y) ∧
      ∀ z ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry G.2) ((t,y),z)

def chosen (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (K T pwr : ℝ) (i : ℕ) (r : Controls) : Sections N :=
  if he : ∃ G, Matches B V W₀ p A₀ J K T pwr i r G then he.choose else 0

theorem Around.selected (ha : Around P₀ a) :
    Matches B V W₀ p A₀ J K T pwr i (alongControl j₀ a)
      (chosen B V W₀ p A₀ J K T pwr i (alongControl j₀ a)) := by
  let G : Sections N := (fun t => P₀.φ (t,a),fun y => P₀.ψ ((y.1,a),y.2))
  have he : ∃ G, Matches B V W₀ p A₀ J K T pwr i (alongControl j₀ a) G := by
    refine ⟨G,fun t ht => ⟨(P₀.vec _ (ha.1 t ht)).1,?_,?_⟩⟩
    · intro y hy
      exact ((P₀.vec _ (ha.1 t ht)).2 y hy).comp
        (f := fun z : ℝ × E N => ((z.1,a),z.2)) (t,y)
        ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
    intro x hx
    have hc : ContinuousAt (fun y : ℝ => ((t,a),y)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually (P₀.Q.isOpen.eventually_mem (ha.2 t ht x hx))] with y hy
    refine ⟨(P₀.whole _ hy).1,fun z hz => ?_⟩
    exact ((P₀.whole _ hy).2 z hz).comp (f := fun w : (ℝ × ℝ) × E N =>
      (((w.1.1,a),w.1.2),w.2)) ((t,y),z)
      (((contDiffAt_fst.fst.prodMk contDiffAt_const).prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd)
  rw [chosen,dite_eq_left he]
  exact he.choose_spec


end Corner.PulsePanel
