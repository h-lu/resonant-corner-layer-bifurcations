module
public import Resonant.FirstTrace.Transfer
public import Resonant.PulseFlow.Window

@[expose] public noncomputable section
namespace Corner.FirstTrace
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
open Away Isolate RankOne Directional
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {t h a b c C K L P p : ℝ} {I : Set ℝ} {m : ℝ → ℝ → X} {u v w : ℝ → X}
  {ι : Type} {R : Regime ι} {G : ι → ℝ → ℝ → X} {F : ι → ℝ → X} {n k : ℕ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : ℝ → X → Y}
    {x : X} {D : Set X} {w₀ : X → Y} {M : ℝ × X → ℝ} {F₁ : ℝ → X → ℝ} {j : ℕ}
    {u₀ : X → ℝ}

open TimeJet
variable {W Q : ℝ → ℝ × X → ℝ} {I₀ : Set ℝ}

lemma parametric {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {G : A → X → Y}
    {y : A} (h : ContDiffAt ℝ ∞ (Function.uncurry G) (y,x)) (l : ℕ) :
    ContDiffAt ℝ ∞ (fun z : A × X => iteratedFDeriv ℝ l (G z.1) z.2) (y,x) := by
  induction l with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ X Y).symm.contDiff.contDiffAt.comp (y,x) h
  | succ l ih =>
    have hg : ContDiffAt ℝ ∞ (Function.uncurry (fun z : A × X =>
        iteratedFDeriv ℝ l (G z.1))) ((y,x),x) :=
      ih.comp (f := fun z : (A × X) × X => (z.1.1,z.2)) ((y,x),x)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (l+1) => X) Y).symm.contDiff.contDiffAt.comp
      (y,x) (hg.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp))

lemma regular_line (h : ContDiffAt ℝ ∞ (Function.uncurry W) (a,t,x)) (l : ℕ) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun a => sectionJet (W a) l t)) (a,x) := by
  let G := fun z : ℝ × X => fun s : ℝ => W z.1 (s,z.2)
  have hg : ContDiffAt ℝ ∞ (Function.uncurry G) ((a,x),t) :=
    h.comp (f := fun z : (ℝ × X) × ℝ => (z.1.1,z.2,z.1.2)) ((a,x),t)
      (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))
  have h₁ := (parametric hg l).comp (f := fun z => (z,t)) (a,x)
    (contDiffAt_id.prodMk contDiffAt_const)
  simp only [Function.uncurry_def,sectionJet,iteratedDeriv_eq_iteratedFDeriv]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => ℝ) ℝ (fun _ => 1)).contDiff.contDiffAt.comp
    (a,x) h₁



lemma section_inf (h : ContDiffAt ℝ ∞ M (t,x)) (l : ℕ) :
    ContDiffAt ℝ ∞ (sectionJet M l t) x := by
  apply contDiffAt_infty.mpr
  intro k
  exact time_reg (h.of_le (by generalize l+k = j; simp))

lemma Extension.line (he : Extension (I₀ ×ˢ D) W Q) (hi : Thick I₀)
    (ht : t ∈ I₀) (l : ℕ) :
    Extension D (fun a => sectionJet (W a) l t) (fun a => sectionJet (Q a) l t) := by
  filter_upwards [he] with a ha
  refine ⟨fun x hx => ?_,fun y hy => ⟨section_inf (ha.2 _ ⟨ht,hy⟩).1 _,
    regular_line (ha.2 _ ⟨ht,hy⟩).2 _⟩⟩
  have hw : ∀ t ∈ I₀, ContDiffAt ℝ ∞ (fun s => W a (s,x)) t :=
    fun t ht => (ha.2 _ ⟨ht,hx⟩).1.comp (f := fun s => (s,x)) t
      (contDiffAt_id.prodMk contDiffAt_const)
  have hq : ∀ t ∈ I₀, ContDiffAt ℝ ∞ (fun s => Q a (s,x)) t :=
    fun t ht => (section_smooth (ha.2 _ ⟨ht,hx⟩).2).comp (f := fun s => (s,x)) t
      (contDiffAt_id.prodMk contDiffAt_const)
  simp only [sectionJet,iteratedDeriv_eq_iteratedFDeriv,
    on_closure hi hw hq (fun _ h => ha.1 ⟨h,hx⟩) l ht]

open Folds
variable {N : ℕ} {B : Base N} {f₀ : ι → RealPath N}

lemma frame (h : ∀ᶠ i in R.l, ∃ Q, Extension (times R p i ×ˢ B.d.closed)
    (fun a => Function.uncurry (modes f₀ i a)) Q) :
    PulseFlow.SmoothFrame B R f₀ p := by
  intro l
  filter_upwards [R.pos,h] with i hi he t ht
  obtain ⟨Q,hQ⟩ := he
  exact ⟨_,(hQ.line (interval hi p) ht l).variation B.ok⟩


end Corner.FirstTrace
