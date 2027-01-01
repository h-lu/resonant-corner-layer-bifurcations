module
public import Resonant.Locality.Low

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}


def band (d : Data N) (D : Set (E N)) (r : ℝ) := d.tube D (Ioo (-r) r)

lemma label_compact (hd : Geometry d) (hD : Label d D) : IsCompact D := by
  have hs := hd.2.2.2.2.2.1
  suffices hc : closure D ⊆ D from hs.of_isClosed_subset (isClosed_of_closure_subset hc) hD.1
  intro y hy
  have hm := closure_minimal hD.1 hs.isClosed hy
  obtain ⟨z,hz,h⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually (same_component hd hm)).exists
  exact (label_iff hD hm (h (hD.1 hz))).mp hz

lemma strip_compact (hd : Geometry d) (hD : Label d D) (r : ℝ) : IsCompact (strip d D r) := by
  let F := fun z : E N × ℝ => d.atR z.1 z.2
  have ht : strip d D r = F '' (D ×ˢ Icc (-r) r) := by
    ext x
    constructor
    · rintro ⟨y,hy,t,ht,rfl⟩
      exact ⟨(y,t),⟨hy,ht⟩,rfl⟩
    rintro ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩
    exact ⟨y,hy,t,ht,rfl⟩
  rw [ht]
  exact ((label_compact hd hD).prod isCompact_Icc).image_of_continuousOn
    (fun z hz => (RefBuild.atR_smooth hd (hD.1 hz.1) z.2).continuousAt.continuousWithinAt)

lemma strip_sub (h : a < b) : strip d D a ⊆ band d D b := by
  rintro _ ⟨y,hy,t,ht,rfl⟩
  exact ⟨y,hy,t,abs_lt.mp ((abs_le.mpr ht).trans_lt h),rfl⟩

lemma band_sub (h : a ≤ b) : band d D a ⊆ strip d D b := by
  rintro _ ⟨y,hy,t,ht,rfl⟩
  exact ⟨y,hy,t,abs_le.mp ((abs_lt.mpr ht).le.trans h),rfl⟩

lemma strip_domain (hd : Geometry d) (hD : Label d D) (hr : r < d.r₀) :
    strip d D r ⊆ d.Ω := by
  obtain ⟨T⟩ := collar hd
  rintro _ ⟨y,hy,t,ht,rfl⟩
  exact T.interior hd (hD.1 hy) ((abs_le.mpr ht).trans_lt hr)

lemma band_open (hd : Geometry d) (hD : Label d D) (hr : r < d.r₀) : IsOpen (band d D r) := by
  obtain ⟨T⟩ := collar hd
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y,hy,t,ht,rfl⟩
  have hy' := hD.1 hy
  have hlt := (abs_lt.mpr ht).trans (hr.trans T.radius)
  have hz := RefBuild.atR_mem (T := T) hd hy' hlt
  have hg := T.local_info _ hz
  have hπ := hg.2.2.1.continuousAt.tendsto
  have hρ := hg.2.1.continuousAt.tendsto
  rw [(T.inverse _ hy' _ hlt).1] at hρ
  rw [(T.inverse _ hy' _ hlt).2] at hπ
  filter_upwards [(RefBuild.region_open T).mem_nhds hz,hπ.eventually (same_component hd hy'),
    hρ.eventually (isOpen_Ioo.mem_nhds ht)] with x hx h₁ h₂
  have hi := T.local_info _ hx
  exact ⟨_,hD.2 _ hy (h₁ hi.2.2.2.1),_,h₂,hi.2.2.2.2.1⟩

lemma Linked.tube (p : Linked v d e D U V) (I : Set ℝ) : d.tube D I = e.tube D I := by
  ext x
  simp only [Data.tube,mem_ofPred_eq]
  exact exists_congr fun y => and_congr_right fun hy => by simp only [p.atR hy]

structure SliceCut (d : Data N) (D : Set (E N)) (a b : ℝ) (f : Field N) : Prop where
  start : 0 < a
  lt : a < b
  stop : b < d.r₀
  reg : ContDiff ℝ ∞ f
  on : ∀ x ∈ strip d D a, f x = 1
  supp : tsupport f ⊆ strip d D b
  bounds : ∀ x, f x ∈ Icc (0:ℝ) 1

lemma cut (hd : Geometry d) (hD : Label d D) (ha : 0 < a) (hab : a < b) (hb : b < d.r₀) :
    ∃ f, SliceCut d D a b f := by
  obtain ⟨f,hf,he,hs,ho⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (band_open hd hD hb) (strip_compact hd hD a).isClosed (strip_sub hab)
  refine ⟨f,ha,hab,hb,hf,fun x h => (ho x).mp h,?_,fun x => he (mem_range_self x)⟩
  rw [tsupport,hs]
  exact closure_minimal (band_sub le_rfl) (strip_compact hd hD b).isClosed

lemma SliceCut.off (hf : SliceCut d D a b f) (hx : x ∉ strip d D b) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hf.supp h))

lemma SliceCut.one (hf : SliceCut d D a b f) (hd : Geometry d) (hD : Label d D)
    (hx : x ∈ band d D a) : f =ᶠ[𝓝 x] 1 :=
  ((band_open hd hD (hf.lt.trans hf.stop)).eventually_mem hx).mono
    (fun y hy => hf.on y (band_sub le_rfl hy))

end Corner.Locality
