module
public import Resonant.Quartic.Low
public import Resonant.ShapeExpansion.Package

@[expose] public noncomputable section
namespace Corner.SlowSpan
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}

/-- Window centered at a possibly nonzero level in one azimuthal degree. -/
def band (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (c r : ℝ) :=
  Submodule.span ℂ {u : Wave | ∃ a, |a-c| ≤ r ∧ CMode v M h m a u}

lemma rapid (hu : u ∈ band v M h m c r) : rapidWave u := by
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨_,_,he⟩ := hu; exact he.1
  | zero => exact zero_rapid
  | add f g _ _ hf hg => exact add_rapid hf hg
  | smul a u _ hf => exact smul_rapid hf a

def Image (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (c : ℝ) (u f : Wave) :=
  ∀ w, rapidWave w →
    cylinderForm v M h m w u - (c:ℂ) * bracket w u = bracket w f

lemma image (D : Realization v M h m) (hu : u ∈ band v M h m c r) :
    ∃ f ∈ band v M h m c r, Image v M h m c u f := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,ha,he⟩ := hu
    have hi : u ∈ band v M h m c r := Submodule.subset_span ⟨a,ha,he⟩
    refine ⟨_,Submodule.smul_mem _ ((a:ℂ)-c) hi,fun w hw => ?_⟩
    rw [he.2.2 _ hw,bracket_mul hw he.1,sub_mul]
  | zero =>
    refine ⟨_,Submodule.zero_mem _,fun w hw => ?_⟩
    have he := form_mul D hw zero_rapid (0:ℂ)
    rw [zero_smul,zero_mul] at he
    rw [he,bracket_zero hw,mul_zero,sub_zero]
  | add a b ha hb ih₁ ih₂ =>
    obtain ⟨f,hf,he⟩ := ih₁
    obtain ⟨g,hg,hh⟩ := ih₂
    refine ⟨_,Submodule.add_mem _ hf hg,fun w hw => ?_⟩
    rw [form_add D hw (rapid ha) (rapid hb),bracket_add hw (rapid ha) (rapid hb),
      bracket_add hw (rapid hf) (rapid hg),← he _ hw,← hh _ hw]
    ring
  | smul a u hu ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨_,Submodule.smul_mem _ a hf,fun w hw => ?_⟩
    rw [form_mul D hw (rapid hu),bracket_mul hw (rapid hu),bracket_mul hw (rapid hf),
      ← he _ hw]
    ring

end Corner.SlowSpan
