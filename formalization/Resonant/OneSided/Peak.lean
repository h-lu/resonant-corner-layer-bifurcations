module
public import Resonant.Locality.Representative
public import Resonant.Concentration.Blowup
public import Resonant.Away.Branch

@[expose] public noncomputable section
namespace Corner.OneSided
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {x y z w : E N} {D : Set (E N)} {f g φ : Field N}
  {i j n M : ℕ} {a b c h r s t R C ε : ℝ} {v : Normal} {U : Family N}
  {ι : Type} {l : Filter ι} {𝓕 : Ultrafilter ι} {e H : ι → ℝ}
  {b₀ X : ι → E N} {ψ : ι → Field N}


open Folds Locality Zoom

structure Peak (d : Data N) (h : ℝ) (φ : Field N) (x : E N) : Prop where
  mem : x ∈ d.closed
  high : h ≤ |φ x|
  nz : φ x ≠ 0
  top : ∀ z ∈ d.closed, |φ z| ≤ |φ x|

lemma peaks (B : Base N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f a φ, Mode B.d h f a φ → ∃ x, Peak B.d h φ x := by
  have hd := B.ok
  have ht : Tendsto (fun h : ℝ => ‖emb B‖*h) (𝓝[>] 0) (𝓝 0) := by
    have ha : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ha.const_mul ‖emb B‖
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_mem_nhdsWithin]
    with h h₁ h₂ f a φ hm
  obtain ⟨y,hy⟩ := hd.2.2.2.2.1
  obtain ⟨x,hx,hmax⟩ := hd.compact.exists_isMaxOn ⟨y,hy.1⟩ (classical_cont hm.1).abs
  have hh : 0 < h := h₂
  have hp : h ≤ |φ x| := by
    by_contra! hn
    let u := Locality.sample B φ
    have hu : ‖u‖ ≤ h := by
      rw [ContinuousMap.norm_le _ hh.le]
      intro z
      rw [Real.norm_eq_abs,← read_sample B (classical_cont hm.1) z]
      exact (le_trans (hmax z.2) hn.le)
    have he : pair B u u = 1 := sample_unit B hm
    have hi := (emb B).le_opNorm u
    rw [Isolate.pair_one he] at hi
    exact h₁.not_ge (hi.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
  exact ⟨x,hx,hp,abs_pos.mp (hh.trans_le hp),fun _ hz => hmax hz⟩

structure Focus (𝓕 : Ultrafilter ι) (d : Data N) (v : Normal) (D : Set (E N))
    (U : Family N) (b₀ X : ι → E N) (H e : ι → ℝ) (ψ : ι → Field N) (y w : E N) : Prop where
  geom : Geometry d
  normal : Calibrated v
  label : Label d D
  ref : Reference v d D U
  view : View 𝓕 d b₀ H y
  site : y ∈ D
  limit : Tendsto e 𝓕 (𝓝 0)
  mode : ∀ᶠ i in 𝓕, Mode d (H i) (U (H i)) (e i) (ψ i)
  peak : ∀ᶠ i in 𝓕, Peak d (H i) (ψ i) (X i)
  center : Tendsto (fun i => Concentration.offset (H i) (b₀ i) (X i)) 𝓕 (𝓝 w)


open Concentration

lemma focus (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hu : Reference v d D U) (hh : Tendsto H 𝓕 (𝓝[>] 0)) (he : Tendsto e 𝓕 (𝓝 0))
    (hm : ∀ᶠ i in 𝓕, Mode d (H i) (U (H i)) (e i) (ψ i)) :
    ∃ b₀ X y w, Focus 𝓕 d v D U b₀ X H e ψ y w := by
  let B : Base N := ⟨d,hd⟩
  obtain ⟨X,hX⟩ := Away.select_eventually ((hm.and (hh.eventually (peaks B))).mono
    fun i hi => hi.2 _ _ _ hi.1)
  obtain ⟨a,ha,c,_,hs⟩ := low_region hd hv hD hu
  obtain ⟨b,_,C,_,hl⟩ := Counting.lower hd hu.1 hu.2.2.1
  have ht : ∀ᶠ i in 𝓕, ∃ y ∈ D, ∃ s ∈ Icc (-c) c,
      X i = d.atR y (H i*s) := by
    filter_upwards [hm,hX,hh.eventually hl,hh.eventually hs,he.eventually (Iic_mem_nhds ha)]
      with i hm hp hl hs he
    have hz := (global_peak hl hm hp.mem hp.nz hp.top).1
    obtain ⟨y,hy,t,ht,hx⟩ := hs _ hp.mem (hz.trans he)
    refine ⟨y,hy,t/H i,abs_le.mp ?_,by rw [mul_div_cancel₀ _ hl.pos.ne',hx]⟩
    rw [abs_div,abs_of_pos hl.pos,div_le_iff₀ hl.pos]
    exact abs_le.mpr ht
  obtain ⟨b₀,hb⟩ := Away.select_eventually ht
  obtain ⟨r,hr⟩ := Away.select_eventually (hb.mono fun _ h => h.2)
  obtain ⟨y,hy,hy'⟩ := cluster (label_compact hd hD) (hb.mono fun _ h => h.1)
  obtain ⟨s,_,hs⟩ := cluster isCompact_Icc (hr.mono fun _ h => h.1)
  have hw : View 𝓕 d b₀ H y := ⟨hb.mono fun _ h => hD.1 h.1,hy',hD.1 hy,hh⟩
  refine ⟨b₀,X,y,s • d.normal y,hd,hv,hD,hu,hw,hy,he,hm,hX,?_⟩
  apply (hs.smul (hw.normal hd)).congr'
  filter_upwards [hr,hw.pos] with i hi hp
  rw [Concentration.offset,hi.2,Data.atR,add_sub_cancel_left,mul_smul,inv_smul_smul₀ hp.ne']

end Corner.OneSided
