module
public import Resonant.Isolate.Orient
public import Resonant.Away.Directional
public import Resonant.Smooth.Combine

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {z z' f₀ g₀ : ι → X B} {α β : ι → ℝ}
open Up
variable {O : Opens ℝ} {K : Set ℝ}

lemma joint_slice (he : ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)) :
    ContDiffAt ℝ ∞ (F t) x :=
  he.comp (f := fun x => (t,x)) _ (contDiffAt_const.prodMk contDiffAt_id)

lemma joint_dir (he : ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)) (j : Fin N) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E N => dir (F p.1) j p.2) (t,x) := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun p : ℝ × E N => F p.1)) ((t,x),x) :=
    he.comp (f := fun p : (ℝ × E N) × E N => (p.1.1,p.2)) ((t,x),x)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (h.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

lemma trace_curve (hr : ∀ t ∈ O, Realizes B (F t) (V₀ t))
    (hf : ∀ t ∈ O, ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry F) (t,x))
    (n : ℕ) : Curve O B n V₀ := by
  have hs : ContDiffOn ℝ ∞ V₀ (O : Set ℝ) := by
    intro t ht
    refine (RepresentsFamily.smooth (B := B) (F := F) (h := t) (V₀ := V₀) ?_).contDiffWithinAt
    exact (O.isOpen.eventually_mem ht).mono fun _ h x => ⟨hf _ h x x.2,hr _ h x⟩
  induction n generalizing V₀ F with
  | zero => exact hs
  | succ n ih =>
    let G := fun j t => dir (F t) j
    let W := fun j t => trace B (G j t)
    have hg (j t) (ht : t ∈ O) : Smooth B.d.closed (G j t) :=
      dir_smooth (fun _ hx => joint_slice (hf _ ht _ hx)) j
    have h₁ (j t) (ht : t ∈ O) : Realizes B (G j t) (W j t) := trace_eq B (hg _ _ ht)
    have h₂ (j t) (ht : t ∈ O) (x) (hx : x ∈ B.d.closed) :
        ContDiffAt ℝ ∞ (Function.uncurry (G j)) (t,x) := joint_dir (hf _ ht _ hx) j
    refine ⟨hs,W,fun t ht => trace_grad (fun _ hx => joint_slice (hf _ ht _ hx)) (hr _ ht),
      fun j => ih (h₁ j) (h₂ j) ?_⟩
    intro t ht
    exact (RepresentsFamily.smooth (B := B) (F := G j) (h := t) (V₀ := W j)
      ((O.isOpen.eventually_mem ht).mono fun _ h x => ⟨h₂ _ _ h x x.2,h₁ _ _ h x⟩)).contDiffWithinAt

lemma curve_compact (hu : ∀ n, Curve O B n V₀) (hk : IsCompact K) (ho : K ⊆ O) :
    ∃ ψ : Family N, ∀ t ∈ K, Realizes B (ψ t) (V₀ t) ∧
      ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry ψ) (t,x) := by
  obtain ⟨g,hg⟩ := combine (D := {y : ℝ × E N | y.2 ∈ B.d.closed})
    (hk.prod B.ok.compact) (joint V₀) (fun ⟨_,_⟩ h => local_joint hu (ho h.1) h.2)
  have he (t) (ht : t ∈ K) (x) (hx : x ∈ B.d.closed) :=
    (hg (t,x) ⟨ht,hx⟩).self_of_nhds
  exact ⟨Function.curry g,fun t ht => ⟨fun x =>
    ((he t ht x x.2).2 x.2).trans (extn_eq _ x.2),fun x hx => (he t ht x hx).1⟩⟩

end Corner.Isolate
