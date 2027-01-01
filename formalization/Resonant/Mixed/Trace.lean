module
public import Resonant.Mixed.ProductDomain
public import Resonant.Mixed.Fields

@[expose] public noncomputable section
namespace Corner.Mixed
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away
variable {ι Y Z W V : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Regime ι} {τ : ι → Y} {n m k : ℕ} {b : Bool}
    {f g : ι → Y → Z} {P : (ι → Z) → Prop} {Q : (ι → W) → Prop}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {U : Family N} {D : Set (E N)} {v : Normal}
    {u w : ι → Y → X B} {σ : ι → ℝ} {I : ι → ℕ} {L A₀ ε : ℝ}

lemma diff_on {s : Set Y} {x : Y} {f g : Y → Z} (hu : UniqueDiffOn ℝ s)
    (he : EqOn f g s) (hx : x ∈ s)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ f x = fderiv ℝ g x := by
  rw [← hf.fderivWithin (hu _ hx),← hg.fderivWithin (hu _ hx),fderivWithin_congr' he hx]

def JointRep (B : Base N) (s : Set Y) (F : Y × E N → ℝ) (u : Y → X B) :=
  ∀ y ∈ s, ContDiffAt ℝ ∞ u y ∧ ∀ x, ∀ hx : x ∈ B.d.closed,
    ContDiffAt ℝ ∞ F (y,x) ∧ F (y,x) = u y ⟨x,hx⟩

variable {s : Set Y} {G : Y × E N → ℝ} {w₀ : Y → X B}

lemma JointRep.step (hr : JointRep B s G w₀) (hs : UniqueDiffOn ℝ s) (v : Y) :
    JointRep B s (fun y => fderiv ℝ G y (v,0)) (fun y => fderiv ℝ w₀ y v) := by
  intro y hy
  have hu := (hr y hy).1
  refine ⟨(hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const,?_⟩
  intro x hx
  have hg := ((hr y hy).2 x hx).1
  refine ⟨(hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const,?_⟩
  let L : X B →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ⟨x,hx⟩
  have he : EqOn (fun t => G (t,x)) (L ∘ w₀) s :=
    fun _ ht => ((hr _ ht).2 x hx).2
  have h₁ := (hg.differentiableAt (by simp)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (𝕜 := ℝ) x y))
  have h₂ := L.hasFDerivAt.comp y (hu.differentiableAt (by simp)).hasFDerivAt
  have h := diff_on hs he hy h₁.differentiableAt h₂.differentiableAt
  change fderiv ℝ (G ∘ fun t => (id t,x)) y = _ at h
  rw [h₁.fderiv,h₂.fderiv] at h
  exact DFunLike.congr_fun h v

lemma jets_le {z : ι → X B} (h : Jets R b n z) (ht : k ≤ n) : Jets R b k z := by
  induction ht with
  | refl => exact h
  | step _ ih => exact ih h.down


variable {S : ι → Set Y} {F : ι → Y × E N → ℝ} {ξ : ι → E N}

lemma Run.joint (h : Fields R τ b n k u) (hk : n ≤ k)
    (hs : ∀ᶠ i in R.l, UniqueDiffOn ℝ (S i) ∧ τ i ∈ S i ∧ ξ i ∈ B.d.closed)
    (hr : ∀ᶠ i in R.l, JointRep B (S i) (F i) (u i)) :
    Path R (fun i => (τ i,ξ i)) b n F := by
  induction n generalizing u F with
  | _ =>
    have hy : ∀ᶠ i in R.l, Smooth B.d.closed (onRight F τ i) := by
      filter_upwards [hs,hr] with i hi he x hx
      exact ((he _ hi.2.1).2 x hx).1.comp (f := fun y => (τ i,y)) x
        (contDiffAt_const.prodMk contDiffAt_id)
    have hu : ∀ᶠ i in R.l, Realizes B (onRight F τ i) (u i (τ i)) :=
      (hs.and hr).mono fun _ hi x => ((hi.2 _ hi.1.2.1).2 x x.2).2
    apply Run.from_product ((hs.and hr).mono fun _ hi =>
      ((hi.2 _ hi.1.2.1).2 _ hi.1.2.2).1)
    · apply Run.of_iterated ((hs.and hy).mono fun _ hi => hi.2 _ hi.1.2.2)
      intro j hj
      obtain ⟨A,hA,he⟩ := (jets_le h.val (hj.trans hk)).spatial hy hu
      exact Cost.of_le hA ((hs.and he).mono fun _ hi => hi.2 _ hi.1.2.2)
    · intro m hm v hv
      first
      | omega
      | rename_i n ih
        obtain rfl : m = n := by omega
        exact ih (h.next hv) (by omega) ((hs.and hr).mono fun i hi => hi.2.step hi.1.1 (v i))

end Corner.Mixed
