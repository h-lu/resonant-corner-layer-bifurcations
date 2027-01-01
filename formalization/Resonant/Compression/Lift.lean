module
public import Resonant.Compression.Atom
public import Resonant.Locality.Tube

@[expose] public noncomputable section
namespace Corner.Compression
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
variable {k : E N → Line}
def lift (T : Collar d) (D : Set (E N)) (k : E N → Line) (f : Field N) : Field N :=
  (d.tube D (window d)).indicator (fun x => k (T.π x) (T.ρ x) * f (T.π x))

lemma lift_at (T : Collar d) (hD : Label d D) (hy : y ∈ D) (ht : t ∈ window d) :
    lift T D k f (d.atR y t) = k y t * f y := by
  have hmem : d.atR y t ∈ d.tube D (window d) := ⟨y,hy,t,ht,rfl⟩
  obtain ⟨hr,hp⟩ := T.inverse y (hD.1 hy) t (short T ht)
  simp [lift,hmem,hp,hr]

lemma lift_out (T : Collar d) (hx : x ∉ d.tube D (window d)) : lift T D k f x = 0 :=
  indicator_of_notMem hx _

lemma inside (hd : Geometry d) (hD : Label d D) : d.tube D (window d) ⊆ d.Ω := by
  obtain ⟨T⟩ := collar hd
  rintro _ ⟨y,hy,t,ht,rfl⟩
  exact (T.local_info _ (RefBuild.atR_mem hd (hD.1 hy) (short T ht))).1

lemma support (hd : Geometry d) (T : Collar d) (hD : Label d D) (hc : Cut χ d.r₀)
    (hk : ∀ y ∈ D, ∀ t, χ t = 0 → k y t = 0) :
    tsupport (lift T D k f) ⊆ d.tube D (tsupport χ) := by
  have hK : IsCompact (tsupport χ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hc.2.2.2.trans Ioo_subset_Icc_self)
  refine closure_minimal ?_ (Tube.compact_image hd (Locality.label_compact hd hD) hD.1 hK).isClosed
  intro x hx
  have hm : x ∈ d.tube D (window d) := by
    by_contra hn
    exact hx (lift_out T hn)
  obtain ⟨y,hy,t,ht,rfl⟩ := hm
  refine ⟨y,hy,t,subset_tsupport χ ?_,rfl⟩
  exact fun he => hx (by rw [lift_at T hD hy ht,hk _ hy t he,zero_mul])

lemma lift_near (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hy : y ∈ D) (ht : |t| < d.r₀) :
    lift T D k f =ᶠ[𝓝 (d.atR y t)] fun x => k (T.π x) (T.ρ x) * f (T.π x) := by
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  have hm : d.atR y t ∈ Locality.band d D b := ⟨y,hy,t,abs_lt.mp hb,rfl⟩
  filter_upwards [(Locality.band_open hd hD hb').eventually_mem hm] with x hx
  exact indicator_of_mem (Locality.band_sub hb'.le hx) _

lemma near_zero (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hx : x ∉ d.Ω) : lift T D k f =ᶠ[𝓝 x] 0 := by
  have hc := Tube.compact_image hd (Locality.label_compact hd hD) hD.1
    (show IsCompact (window d) from isCompact_Icc)
  filter_upwards [hc.isClosed.isOpen_compl.eventually_mem
    (show x ∈ (d.tube D (window d))ᶜ from fun h => hx (inside hd hD h))] with z hz
  exact lift_out T hz



lemma lift_reg (hd : Geometry d) (T : Collar d) (hD : Label d D) (hc : Cut χ d.r₀)
    (hk : ∀ y ∈ D, ∀ t, χ t = 0 → k y t = 0)
    (hr : ∀ y ∈ D, ∀ t ∈ window d, ContDiffAt ℝ 2 (fun p : E N × ℝ => k p.1 p.2) (y,t))
    (hf : ∀ y ∈ D, ContDiffAt ℝ 2 f y) : ContDiff ℝ 2 (lift T D k f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport (lift T D k f)
  · obtain ⟨y,hy,t,ht,rfl⟩ := support hd T hD hc hk hx
    have hs := abs_lt.mpr (hc.2.2.2 ht)
    have hi := T.local_info _ (RefBuild.atR_mem hd (hD.1 hy) (hs.trans T.radius))
    have hp := hi.2.2.1.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
    have hρ := hi.2.1.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
    obtain ⟨h₁,h₂⟩ := T.inverse y (hD.1 hy) t (hs.trans T.radius)
    apply ContDiffAt.congr_of_eventuallyEq _ (lift_near hd T hD hy hs)
    have h₃ := hr _ hy t (abs_le.mp hs.le)
    have h₄ := hf _ hy
    rw [← show (T.π (d.atR y t),T.ρ (d.atR y t)) = (y,t) by rw [h₂,h₁]] at h₃
    rw [← h₂] at h₄
    exact (h₃.comp (f := fun x => (T.π x,T.ρ x)) _ (hp.prodMk hρ)).mul (h₄.comp _ hp)
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

lemma lift_classical (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hf : ∀ y ∈ D, ContDiffAt ℝ 2 f y) :
    ClassicalField d (lift T D (atom v d χ h) f) := by
  have hr := lift_reg (k := atom v d χ h) hd T hD hc (fun _ _ _ => atom_zero)
    (fun _ hy _ ht => atom_reg hv hd hc hh (hD.1 hy) ht) hf
  refine ⟨fun _ _ => hr.contDiffAt,?_⟩
  intro x hx e _
  rw [hd.isOpen.frontier_eq] at hx
  rw [(near_zero (k := atom v d χ h) (f := f) hd T hD hx.2).fderiv_eq]
  simp


end Corner.Compression
