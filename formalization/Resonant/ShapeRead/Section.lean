module
public import Resonant.ShapeRead.Family

@[expose] public noncomputable section
namespace Corner.ShapeRead
open Set Filter Topology Metric MeasureTheory Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeBox (Hub)
open ShapeOrbit (observe)
open Orbit (translate grad action coefficientX coefficientZ localTest)
variable {i j k l m n : ℕ} {x z t : ℝ} {p q : Plane} {f : Wave} {y : Hub} {u : H}
  {W : Plane → Wave} {G : Hub → H} {ι : Type} {R : Regime ι} {b : Bool}
variable {X Y Z V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {a : X} {r : Y} {d : V}
  {F : X × Y → Z} {A : V → X × Y → Z} {g : ι → X × Y → Z}

def sectionD (k : ℕ) (F : ℝ × X → Y) (p : X) :=
  iteratedDeriv k (fun t => F (t,p)) 0

lemma iterated_at {F : X → ℝ → Y}
    (h : ContDiffAt ℝ ∞ (Function.uncurry F) (a,t)) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun p : X × ℝ => iteratedDeriv k (F p.1) p.2) (a,t) := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]; exact h
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    exact right_at ih 1

lemma family_section {F : V → ℝ × X → Y}
    (h : ContDiffAt ℝ ∞ (Function.uncurry F) (d,0,a)) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun p : V × X => sectionD k (F p.1) p.2) (d,a) := by
  have h' := h.comp (f := fun p : (V × X) × ℝ => (p.1.1,p.2,p.1.2)) ((d,a),0)
    (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))
  exact (iterated_at (F := fun p : V × X => fun t => F p.1 (t,p.2)) h' k).comp
    (f := fun p : V × X => (p,(0:ℝ))) (d,a) (contDiffAt_id.prodMk contDiffAt_const)

lemma section_at {F : ℝ × X → Y} (h : ContDiffAt ℝ ∞ F (0,a)) (k : ℕ) :
    ContDiffAt ℝ ∞ (sectionD k F) a := by
  have h' := h.comp (f := fun p : X × ℝ => (p.2,p.1)) (a,0)
    (contDiffAt_snd.prodMk contDiffAt_fst)
  exact (iterated_at (F := fun x => fun t => F (t,x)) h' k).comp
    (f := fun p : X => (p,(0:ℝ))) a (contDiffAt_id.prodMk contDiffAt_const)

lemma section_path {g : ι → ℝ × X → Y} (h : Mixed.Path R (fun _ => 0) b (n+k) g) :
    Mixed.Path R (fun _ => 0) b n (fun i => sectionD k (g i)) :=
  Run.pre (σ := fun _ => 0) (ContinuousLinearMap.inr ℝ ℝ X)
    (JetPull.times_path (a := fun _ => (0:X)) (n := n) (k := k) h)

lemma section_apply {F : ℝ × X → Y} (h : ContDiffAt ℝ ∞ F (0,a)) (k : ℕ)
    (L : Y →L[ℝ] Z) :
    L (sectionD k F a) = sectionD k (L ∘ F) a := by
  have ht := h.comp (f := fun t : ℝ => (t,a)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  rw [sectionD,sectionD,iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv]
  exact congrArg (fun A : (ℝ [×k]→L[ℝ] Z) => A fun _ => 1)
    (L.iteratedFDeriv_comp_left ht (i := k) (by simp)).symm

lemma section_map {F : ℝ × X → Y} {B : ℝ × X → Z}
    (h : ContDiffAt ℝ ∞ F (0,a)) (k : ℕ) (L : Y →L[ℝ] Z)
    (he : L ∘ F =ᶠ[𝓝 (0,a)] B) :
    L ∘ sectionD k F =ᶠ[𝓝 a] sectionD k B := by
  have hc : ContinuousAt (fun x : X => ((0:ℝ),x)) a :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually ((h.of_le (show (k : ℕ∞ω) ≤ ∞ by simp)).eventually
    (by simp)),hc.eventually (eventually_eventually_nhds.mpr he)] with x hx he'
  have ht := hx.comp (f := fun t : ℝ => (t,x)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have he'' : (fun t : ℝ => L (F (t,x))) =ᶠ[𝓝 0] (fun t => B (t,x)) :=
    (show ContinuousAt (fun t : ℝ => (t,x)) 0 from
      continuousAt_id.prodMk continuousAt_const).eventually he'
  refine Eq.trans ?_ (he''.iteratedDeriv_eq k)
  simp only [Function.comp_apply,sectionD,iteratedDeriv_eq_iteratedFDeriv]
  exact congrArg (fun A : (ℝ [×k]→L[ℝ] Z) => A fun _ => 1)
    (L.iteratedFDeriv_comp_left ht (i := k) le_rfl).symm

end Corner.ShapeRead
