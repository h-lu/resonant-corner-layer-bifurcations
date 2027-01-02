module
public import Resonant.Control.Track

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}
open Directional
variable {hh : Down H} {P Q : ℕ → Controls → ℝ → X}
  {R : ℕ → Controls → ℝ → Y} {S : ℕ → Controls → ℝ → ℝ}
  {W : ℕ → Controls → ℝ → X →L[ℝ] Y} {s : ℕ → ℝ}

def Origin (hh : Down H) (f : ℕ → Controls → X) :=
  Tendsto (point f) (indexed hh ControlLine).l (𝓝 0)

lemma Vanishing.origin (hf : Vanishing f) (hh : Down H) : Origin hh f := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply indexed_iff.mpr
  filter_upwards [hf _ (half_pos hε)] with i hi j
  rw [dist_zero_right]
  exact ((hi _ j.1.2).1).trans_lt (half_lt_self hε)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
lemma Origin.prod (hf : Origin hh f) (hu : Origin hh u) :
    Origin hh (fun i r => (f i r,u i r)) := Tendsto.prodMk_nhds hf hu

omit [NormedSpace ℝ X] in
lemma Origin.observe (hf : Origin hh f) :
    Tendsto (Directional.start (observe f)) (RankOne.across (indexed hh ControlLine) only).l
      (𝓝 0) := by
  refine (Tendsto.comp hf (RankOne.range_fst _ only)).congr' ?_
  exact Eventually.of_forall fun j => (line_zero f j.1).symm

lemma Origin.germ (hf : Origin hh f) (hp : Poly H f) {G : X → Prop} (hg : ∀ᶠ x in 𝓝 0, G x) :
    ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ a in 𝓝 (0:ℝ),
      ∀ᶠ x in 𝓝 (f i (move r u a)), G x := by
  have he := (hp.one hh).stable (P := fun _ y => ∀ᶠ x in 𝓝 y, G x)
    (hf.observe.eventually hg.eventually_nhds.eventually_nhds)
  filter_upwards [indexed_iff.mp he] with i hi r u hr hu
  exact (hi (⟨r,hr⟩,⟨u,hu⟩)).mono fun _ ha => ha () trivial

lemma Track.map (h : Track hh P) {G : X → Y} (hg : ContDiffAt ℝ ω G 0)
    (ho : Origin hh (fun i r => P i r 0)) : Track hh (fun i r t => G (P i r t)) :=
  fun k => (h k).map hg ho.observe

lemma Poly.prod (hf : Poly H f) (hu : Poly H u) (hh : Down H) :
    Poly H (fun i r => (f i r,u i r)) :=
  poly_of_one (hh := hh) ((hf.one hh).prod (hu.one hh))

lemma Poly.pow {f : ℕ → Controls → ℝ} (hf : Poly H f) (hh : Down H) (n : ℕ) :
    Poly H (fun i r => f i r ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact (Rate.fixed H (1:ℝ)).poly
  | succ n ih => simp only [pow_succ]; exact ih.mul hf hh


end Corner.Control
