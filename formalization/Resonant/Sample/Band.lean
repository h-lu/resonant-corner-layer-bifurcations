module
public import Resonant.Sample.Inputs

@[expose] public noncomputable section
namespace Corner.Sample
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside RefBuild Mobile Shore
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]


variable {P : Pool N} {b : ι → Spot P}
    (hb : ∀ i, (b i).x ∈ band (b i).c.base.d)
include hb

lemma in_tube (i : ι) : (b i).x ∈ region (b i).c.base.tube :=
  (hb i).2.trans_lt (b i).c.base.tube.radius

lemma signed_seen : Seen b signed := by
  apply unvaried b (fun _ _ => rfl)
  refine ⟨fun i => coord_smooth _ _ (in_tube hb i),fun k => ?_⟩
  obtain ⟨C,hC,h⟩ := signed_bounds P.compact k
  exact ⟨C,hC,fun i => h _ (b i).member _ _ (hb i)⟩

lemma foot_seen : Seen b projectFoot := by
  apply unvaried b (fun _ _ => rfl)
  refine ⟨fun i => ((b i).c.base.tube.local_info _ (in_tube hb i)).2.2.1,fun k => ?_⟩
  obtain ⟨C,hC,h⟩ := projection_bounds P.compact k
  exact ⟨C,hC,fun i => h _ (b i).member _ _ (hb i)⟩

lemma scale_seen : Seen b scale := by
  apply unvaried b (fun _ _ => rfl)
  refine ⟨fun i => (scale_pos (b i).c.base.valid _).1 _ (in_tube hb i),fun k => ?_⟩
  obtain ⟨C,hC,h⟩ := scale_bounds P.compact k
  exact ⟨C,hC,fun i => h _ (b i).member _ _ (hb i)⟩

lemma scale_range :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioi 0 ∧ ∀ i, scale (b i).site (b i).x ∈ K := by
  obtain ⟨C,hC,hu⟩ := (scale_seen hb).value
  obtain ⟨c,hc,hl⟩ := scale_lower P.compact
  refine ⟨Icc c C,isCompact_Icc,fun _ hx => hc.trans_le hx.1,fun i => ⟨?_,?_⟩⟩
  · exact hl _ (b i).member (b i).c.base.tube _ (hb i)
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hu i)

omit hb in
lemma normal_seen (hs : ∀ i, (b i).x ∈ (b i).c.base.d.surface) :
    Seen b (fun a => a.d.normal) := by
  apply unvaried b (fun _ _ => rfl)
  refine ⟨fun i => ?_,fun k => ?_⟩
  · have hd := (b i).c.base.valid
    have hy := hs i
    have he : Twin (b i).c.base.d (b i).c.base.d (b i).x :=
      ⟨hd,hd,hy,hy,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    exact (he.normal 0).here
  obtain ⟨C,hC,h⟩ := normal_bounds P.compact k
  exact ⟨C,hC,fun i => h _ (b i).member _ (hs i)⟩


end Corner.Sample
