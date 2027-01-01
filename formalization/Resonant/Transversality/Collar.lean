module
public import Resonant.Transversality.Crossing

@[expose] public noncomputable section
namespace Corner.Transversality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y : E N} {D K U : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b k h r s t R C ε : ℝ} {u v w z : X B} {H : ℕ → ℝ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {π : Z →L[ℝ] X B} {c : Z}


open Outside Locality

structure Testing (d : Data N) (D : Set (E N)) (r : ℝ) (K : Set (E N)) : Prop where
  sub : K ⊆ d.tube D (Icc 0 r)
  inside : K ⊆ d.Ω
  ne : (interior K).Nonempty
  positive : ∃ a > 0, ∀ x ∈ K, a ≤ |d.q x|

lemma testing (hd : Geometry d) (hD : Label d D) (hne : D.Nonempty) (hr : r ∈ Ioo 0 d.r₀) :
    ∃ K, Testing d D r K := by
  obtain ⟨T⟩ := collar hd
  obtain ⟨y,hy⟩ := hne
  obtain ⟨t,ht,ht'⟩ := exists_between hr.1
  have ht₀ : |t| < d.r₀ := (abs_of_pos ht).trans_lt (ht'.trans hr.2)
  have hy' := hD.1 hy
  have hq := abs_pos.mpr (T.away hd hy' ht₀ ht.ne')
  let a := |d.q (d.atR y t)|/2
  let K := d.tube D (Icc 0 r) ∩ {x | a ≤ |d.q x|}
  refine ⟨K,fun _ h => h.1,?_,⟨d.atR y t,mem_interior_iff_mem_nhds.mpr ?_⟩,
    a,half_pos hq,fun _ h => h.2⟩
  · rintro _ ⟨⟨z,hz,s,hs,rfl⟩,_⟩
    exact T.interior hd (hD.1 hz) ((abs_of_nonneg hs.1).trans_lt (hs.2.trans_lt hr.2))
  have hh : d.atR y t ∈ band d D r :=
    ⟨y,hy,t,abs_lt.mp ((abs_of_pos ht).trans_lt ht'),rfl⟩
  have hρ := (T.local_info _ (RefBuild.atR_mem (T := T) hd hy' (ht₀.trans T.radius))).2.1.continuousAt
  have hs := hρ.tendsto
  rw [(T.inverse _ hy' _ (ht₀.trans T.radius)).1] at hs
  have hq' := (hd.gap_smooth _ (subset_closure (T.interior hd hy' ht₀))).continuousAt.abs
  filter_upwards [(band_open hd hD hr.2).mem_nhds hh,hs.eventually (lt_mem_nhds ht),
    hq'.eventually (lt_mem_nhds (half_lt_self hq))] with x hx hp h
  refine ⟨?_,le_of_lt h⟩
  obtain ⟨z,hz,s,hs,rfl⟩ := hx
  rw [(T.inverse _ (hD.1 hz) _ ((abs_lt.mpr hs).trans (hr.2.trans T.radius))).1] at hp
  exact ⟨z,hz,s,⟨hp.le,hs.2.le⟩,rfl⟩

lemma eventually_clear (hK : Testing B.d D r K) (hD : Label B.d D) (hr : r < B.d.r₀)
    (C : ℝ) (M : ℕ) : ∀ᶠ h in 𝓝[>] (0:ℝ), clear B (interior K) D C M h := by
  obtain ⟨a,ha,hs⟩ := hK.positive
  have ht : Tendsto (fun h : ℝ => C*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝[>] 0)).mono_right nhdsWithin_le_nhds |>.const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos ha))] with h hh f hf
  refine ⟨a/2,half_pos ha,fun x hx => ?_⟩
  rw [ContinuousMap.sub_apply,mean_apply,← read_sol B hf.2.1.1 x]
  have he := hs _ (interior_subset hx)
  obtain ⟨y,hy,t,ht,he'⟩ := hK.sub (interior_subset hx)
  have hb := (abs_le.mp (Outside.trace_bound hf.2.1 (hD.1 hy)
    ((abs_of_nonneg ht.1).trans_lt (ht.2.trans_lt hr)))).1
  rw [← he'] at hb
  linarith

end Corner.Transversality
