module
public import Resonant.Isolate.Curve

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

lemma field_congr (hf : ClassicalField B.d f) (he : Same B.d f g)
    (hg : ∀ x ∈ B.d.closed, ContDiffAt ℝ 2 g x) : ClassicalField B.d g := by
  refine ⟨hg,fun x hx ν hν => ?_⟩
  have hv := derivative_congr B.ok.isOpen he (fun x hx => (hf.1 x hx).of_le (by decide))
    (fun x hx => (hg x hx).of_le (by decide))
  rw [← hv (frontier_subset_closure hx)]
  exact hf.2 x hx ν hν

lemma P_congr (he : Same B.d f g) (hx : x ∈ B.d.Ω) (h : ℝ) (φ : Field N) :
    P B.d h φ f x = P B.d h φ g x := by
  have h' : EqOn f g B.d.Ω := he.mono subset_closure
  have e := h'.eventuallyEq_of_mem (B.ok.isOpen.mem_nhds hx)
  rw [P,P,Lin,Lin,e.eq_of_nhds,UC.lap_congr e]

lemma mode_real (ht : At B U h) (hu : UnitAt B U h i v)
    (hr : Realizes B φ v) (hf : Smooth B.d.closed φ) :
    Mode B.d h (U h) (level B U i h) φ := by
  obtain ⟨g,hg,he⟩ := ht.realize hu.fixed hu.norm
  have hh : Same B.d g φ := Realizes.eq he hr
  refine ⟨field_congr hg.1 hh (fun _ hx => (hf _ hx).of_le (by simp)),
    (pair_rep hr hr).symm.trans hu.norm,fun x hx => ?_⟩
  rw [← P_congr hh hx,hg.2.2 x hx,hh (subset_closure hx)]

lemma vector_curve (hs : Interval B U ε) (ho : (O : Set ℝ) ⊆ Ioo 0 ε)
    (hf : ∀ t ∈ O, Frame B U t i a b) (n : ℕ) :
    Curve O B n (vector B U i) := by
  have hd (t) (ht : t ∈ O) := vector_smooth hs (ho ht)
    ((O.isOpen.eventually_mem ht).mono fun _ h => (hf _ h).margin) (hf t ht).oriented
  have hl : ContDiffOn ℝ ∞ (reduced B U i) (O : Set ℝ) :=
    fun t ht => ((hd t ht).1.div (contDiffAt_id.pow 2)
      (pow_ne_zero _ (ho ht).1.ne')).contDiffWithinAt
  induction n with
  | zero => exact fun _ ht => (hd _ ht).2.contDiffWithinAt
  | succ n ih =>
    have hp : Curve O B n (fun t => 1-potential B U t) := by
      apply trace_curve (F := fun t x => 1 - scalarPot B.d U t x)
      · intro t ht x
        exact congrArg (fun r : ℝ => 1-r) ((hs t (ho ht)).eval x)
      exact fun _ ht _ hx => contDiffAt_const.sub
        (((potential_rep hs (ho ht)).self_of_nhds ⟨_,hx⟩).1)
    have he := ((hp.mul ih).add (ih.smul hl)).S
    exact he.congr fun _ ht => (hf _ ht).unit.fixed.symm

lemma compact_frame (hs : Interval B U ε) (ho : (O : Set ℝ) ⊆ Ioo 0 ε)
    (hf : ∀ t ∈ O, Frame B U t i a b) (hk : IsCompact K) (ht : K ⊆ O) :
    ∃ ψ : Family N, ∀ t ∈ K, Realizes B (ψ t) (vector B U i t) ∧
      (∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry ψ) (t,x)) ∧
      Mode B.d t (U t) (level B U i t) (ψ t) ∧ ContDiffAt ℝ ∞ (level B U i) t := by
  obtain ⟨ψ,hψ⟩ := curve_compact (vector_curve hs ho hf) hk ht
  refine ⟨ψ,fun t h => ?_⟩
  obtain ⟨he,hj⟩ := hψ _ h
  have hr := ht h
  exact ⟨he,hj,mode_real (hs t (ho hr)) (hf t hr).unit he (fun _ hx => joint_slice (hj _ hx)),
    (vector_smooth hs (ho hr) ((O.isOpen.eventually_mem hr).mono fun _ h' =>
      (hf _ h').margin) (hf t hr).oriented).1⟩

end Corner.Isolate
