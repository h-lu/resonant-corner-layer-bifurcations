module
public import Resonant.ShapeRead.Section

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

abbrev Inputs := ℝ × ℝ × Plane
abbrev All := ℝ × Inputs

def order (r : All) : Hub := ((r.2.2.1,r.2.1),r.2.2.2,r.1)
lemma order_smooth : ContDiff ℝ ∞ order := by unfold order; fun_prop
lemma order_zero : order 0 = 0 := rfl

def start (G : Hub → H) := enhance G ∘ order
def form (G : Hub → H) (j k l : ℕ) :=
  sectionD k (sectionD l (sectionD j (start G)))

lemma start_at (h : ContDiffAt ℝ ∞ G 0) : ContDiffAt ℝ ∞ (start G) 0 :=
  (enhance_at h).comp (f := order) 0 order_smooth.contDiffAt

lemma form_at (h : ContDiffAt ℝ ∞ G 0) (j k l : ℕ) :
    ContDiffAt ℝ ∞ (form G j k l) 0 :=
  section_at (section_at (section_at (start_at h) j) l) k

lemma form_path {D : ι → Hub → H}
    (h : ∀ n, Mixed.Path R (fun _ => 0) b n D) (j k l n : ℕ) :
    Mixed.Path R (fun _ => 0) b n (fun i => form (D i) j k l) :=
  section_path (k := k) (section_path (k := l) (section_path (k := j)
    (pre_path (u := order) (f := fun i => enhance (D i)) order_smooth.contDiffAt order_zero (enhance_path (h _)))))

lemma family_form {D : X → Hub → H}
    (h : ContDiffAt ℝ ∞ (Function.uncurry D) (a,0)) (j k l : ℕ) :
    ContDiffAt ℝ ∞ (fun r : X × Plane => form (D r.1) j k l r.2) (a,0) := by
  have ht := (family_enhance h).comp (f := fun p : X × All => (p.1,order p.2)) (a,0)
    (contDiffAt_fst.prodMk (order_smooth.comp contDiff_snd).contDiffAt)
  have hu := family_section (F := fun x => start (D x)) (a := 0) ht j
  have hv := family_section (F := fun x => sectionD j (start (D x))) (a := 0) hu l
  exact family_section (F := fun x => sectionD l (sectionD j (start (D x)))) (a := 0) hv k

lemma twice {A : ℝ × ℝ × X → Y} {B : ℝ × ℝ × X → V}
    (h : ContDiffAt ℝ ∞ A (0,0,a)) (h' : ContDiffAt ℝ ∞ B (0,0,a))
    (L : Y →L[ℝ] Z) (M : V →L[ℝ] Z)
    (he : L ∘ A =ᶠ[𝓝 (0,0,a)] M ∘ B) (k l : ℕ) :
    L ∘ sectionD k (sectionD l A) =ᶠ[𝓝 a] M ∘ sectionD k (sectionD l B) := by
  have he' := (section_map h l L he).trans
    (section_map h' l M EventuallyEq.rfl).symm
  exact (section_map (section_at h l) k L he').trans
    (section_map (section_at h' l) k M EventuallyEq.rfl).symm

end Corner.ShapeRead
