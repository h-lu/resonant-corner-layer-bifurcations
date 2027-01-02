module
public import Resonant.Zoom.Line
public import Resonant.Outside.Collar

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}



lemma normal_inf (hd : Geometry d) (hy : y ∈ d.surface) : ContDiffAt ℝ ∞ d.normal y := by
  have hg := smooth_grad (k := ∞) ((hd.gap_smooth _ hy.1).of_le (by simp))
  have hp : 0 < ‖_root_.gradient d.q y‖ := hd.positive _ hy
  exact ((hg.norm ℝ (norm_pos_iff.mp hp)).inv hp.ne').smul hg

structure View (l : Filter ι) (d : Data N) (a : ι → E N) (h : ι → ℝ) (y : E N) : Prop where
  center : ∀ᶠ i in l, a i ∈ d.surface
  tend : Tendsto a l (𝓝 y)
  base : y ∈ d.surface
  small : Tendsto h l (𝓝[>] 0)

namespace View
variable (V : View l d a h y)
include V

lemma pos : ∀ᶠ i in l, 0 < h i := V.small.eventually (eventually_mem_nhdsWithin)
lemma zero : Tendsto h l (𝓝 0) := V.small.mono_right nhdsWithin_le_nhds

lemma moved {u : ι → E N} (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => a i + h i • u i) l (𝓝 y) := by
  simpa using V.tend.add (V.zero.smul hu)

lemma near {S : Set (E N)} (hs : S ∈ 𝓝 y) (R : ℝ) :
    ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → a i + h i • x ∈ S := by
  obtain ⟨δ,hδ,hS⟩ := Metric.mem_nhds_iff.mp hs
  have ht : Tendsto (fun i => ‖h i‖ * R + dist (a i) y) l (𝓝 0) := by
    simpa using (V.zero.norm.mul_const R).add (V.tend.dist (tendsto_const_nhds (x := y)))
  filter_upwards [ht.eventually (Iio_mem_nhds hδ)] with i hi x hx
  apply hS
  rw [mem_ball]
  refine (dist_triangle _ (a i) _).trans_lt (lt_of_le_of_lt ?_ hi)
  rw [dist_eq_norm (a i + _),add_sub_cancel_left,norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) le_rfl

lemma inside (hd : Geometry d) (R : ℝ) :
    ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → a i + h i • x ∈ d.Ω :=
  V.near (hd.isOpen.mem_nhds (hd.2.2.2.2.2.2.1 V.base)) R

end View

structure Slice (l : Filter ι) (d : Data N) (a : ι → E N) (h : ι → ℝ) (y x : E N)
    (b : ι → E N) (r : ι → ℝ) (s : ℝ) : Prop where
  view : View l d b h y
  level : Tendsto r l (𝓝 s)
  rep : ∀ᶠ i in l, d.atR (b i) (h i*r i) = a i + h i • x

lemma View.slice (V : View U d a h y) (hd : Geometry d) (x : E N) :
    ∃ b r s, Slice U d a h y x b r s := by
  obtain ⟨T⟩ := collar hd
  let q := fun i => a i + h i • x
  let r := fun i => T.ρ (q i) / h i
  have hq : Tendsto q U (𝓝 y) := V.moved tendsto_const_nhds
  have hv := hq.eventually (T.near hd V.base)
  have ht : Tendsto (fun i => T.π (q i)) U (𝓝 y) := by
    have hp := (T.local_info _ (T.near hd V.base).self_of_nhds).2.2.1.continuousAt.tendsto.comp hq
    rwa [(T.base hd V.base).2] at hp
  have hr : ∀ᶠ i in U, r i ∈ Icc (-‖x‖) ‖x‖ := by
    filter_upwards [hv,V.pos,V.center] with i hi hh ha
    dsimp only [r]
    rw [Set.mem_Icc,← abs_le,abs_div,abs_of_pos hh,div_le_iff₀ hh,(T.local_info _ hi).2.2.2.2.2.1]
    apply (infDist_le_dist_of_mem ha).trans
    dsimp only [q]
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hh,mul_comm]
  obtain ⟨s,_,hs⟩ := cluster isCompact_Icc hr
  refine ⟨_,r,s,⟨hv.mono fun _ hi => (T.local_info _ hi).2.2.2.1,ht,V.base,V.small⟩,hs,?_⟩
  filter_upwards [hv,V.pos] with i hi hh
  dsimp only [r]
  rw [mul_div_cancel₀ _ hh.ne']
  exact (T.local_info _ hi).2.2.2.2.1.symm

end Corner.Zoom

