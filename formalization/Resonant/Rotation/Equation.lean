module
public import Resonant.Rotation.Operator

@[expose] public noncomputable section
namespace Corner.Rotation
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}

def solves (d : Data (k+1)) (j : ℕ) (h : ℝ) (u : Field (k+1)) :=
  0 < h ∧ ClassicalField d u ∧
    ∀ a ∈ d.Ω, -(h^3)*weighted j u a + (u a - d.p a)^2 - (d.q a)^2 = 0

lemma classical_iff (hd : Geometry d) (hp : HalfSpace d) (p : Field (k+1)) (r : ℝ) (j : ℕ) :
    ClassicalField (rotated d j r) (p ∘ quotient (k+1) j) ↔ ClassicalField d p := by
  constructor
  · rintro ⟨hf,hg⟩
    have hu : ∀ a ∈ d.closed, ContDiffAt ℝ 2 p a := by
      intro a ha
      have hs := section_eq (pole_norm j) (hp _ ha).le
      have hx : ray (pole j) a ∈ (rotated d j r).closed := by
        rwa [closed hp,mem_preimage,hs]
      have he := (hf _ hx).comp a (ray (k := k) (pole j)).contDiff.contDiffAt
      apply he.congr_of_eventuallyEq
      filter_upwards [(tau_smooth k).continuous.continuousAt.eventually
        (lt_mem_nhds (hp _ ha))] with b hb
      simp only [Function.comp_apply,section_eq (pole_norm j) (show 0 ≤ tau b from le_of_lt hb)]
    exact ⟨hu,(neumann hd hp r j hu).mp hg⟩
  rintro ⟨hu,hg⟩
  refine ⟨?_,(neumann hd hp r j hu).mpr hg⟩
  rw [closed hp]
  exact fun x hx => (hu _ hx).comp x ((smooth (hp _ hx)).of_le (by simp))

lemma equation (hp : HalfSpace d) (hu : ClassicalField d p)
    (hx : quotient (k+1) j x ∈ d.Ω) (r h : ℝ) :
    F (rotated d j r) h (p ∘ quotient (k+1) j) x =
      let a := quotient (k+1) j x;
      -(h^3)*weighted j p a + (p a - d.p a)^2 - (d.q a)^2 := by
  rw [F,lap (hp _ (subset_closure hx)) (hu.1 _ (subset_closure hx))]
  rfl

lemma solves_iff (hd : Geometry d) (hp : HalfSpace d) (p : Field (k+1)) (r h : ℝ) (j : ℕ) :
    Solves (rotated d j r) h (p ∘ quotient (k+1) j) ↔ solves d j h p := by
  rw [Solves,classical_iff hd hp]
  constructor
  · rintro ⟨hh,hu,he⟩
    refine ⟨hh,hu,fun a ha => ?_⟩
    have hs := section_eq (pole_norm j) (hp _ (subset_closure ha)).le
    have hx : quotient (k+1) j (ray (pole j) a) ∈ d.Ω := by rwa [hs]
    specialize he _ hx
    rwa [equation hp hu hx,hs] at he
  rintro ⟨hh,hu,he⟩
  exact ⟨hh,hu,fun x hx => (equation hp hu hx r h).trans (he _ hx)⟩

end Corner.Rotation
