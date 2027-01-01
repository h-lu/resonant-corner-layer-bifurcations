module
public import Resonant.Surface.Tangent

@[expose] public noncomputable section
namespace Corner.Surface
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}

def slab (s : ℝ) := Icc (-s) s

def extend (T : Collar d) (D : Set (E N)) (χ : Line) (X : E N → E N) : E N → E N :=
  (d.tube D (window d)).indicator ((χ ∘ T.ρ) • (X ∘ T.π))

lemma across (hd : Geometry d) (hD : Label d D) (T : Collar d)
    (hy : y ∈ D) (ht : |t| < d.r₀) (χ : Line) (X : E N → E N) :
    extend T D χ X =ᶠ[𝓝 (d.atR y t)] (χ ∘ T.ρ) • (X ∘ T.π) := by
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  have hm : d.atR y t ∈ Locality.band d D b := ⟨y,hy,t,abs_lt.mp hb,rfl⟩
  filter_upwards [(Locality.band_open hd hD hb').eventually_mem hm] with x hx
  exact indicator_of_mem (Locality.band_sub hb'.le hx) _

lemma supported (hd : Geometry d) (hD : Label d D) (T : Collar d)
    (hs : tsupport χ ⊆ Ioo (-s) s) (X : E N → E N) :
    tsupport (extend T D χ X) ⊆ d.tube D (slab s) := by
  refine closure_minimal ?_ (Tube.compact_image hd (Locality.label_compact hd hD)
    hD.1 isCompact_Icc).isClosed
  intro x hx
  have hm : x ∈ d.tube D (window d) := by
    by_contra hn
    exact hx (indicator_of_notMem hn _)
  obtain ⟨y,hy,t,ht,rfl⟩ := hm
  have he := (T.inverse _ (hD.1 hy) t (short T ht)).1
  refine ⟨y,hy,t,Ioo_subset_Icc_self (hs (subset_tsupport χ ?_)),rfl⟩
  intro h
  apply hx
  rw [extend,indicator_of_mem (show d.atR y t ∈ d.tube D (window d) from ⟨y,hy,t,ht,rfl⟩),
    Pi.smul_apply',Function.comp_apply,he,h,zero_smul]

lemma smooth_extend (hd : Geometry d) (hD : Label d D) (T : Collar d) (ht : s < d.r₀)
    (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo (-s) s)
    (hx : ∀ y ∈ D, ContDiffAt ℝ 1 X y) : ContDiff ℝ 1 (extend T D χ X) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hm : x ∈ tsupport (extend T D χ X)
  · obtain ⟨y,hy,t,hr,rfl⟩ := supported hd hD T hs X hm
    have hb := (abs_le.mpr hr).trans_lt ht
    have hi := T.local_info _ (RefBuild.atR_mem hd (hD.1 hy) (hb.trans T.radius))
    have hg : ContDiffAt ℝ 1 X (T.π (d.atR y t)) := by
      rw [(T.inverse _ (hD.1 hy) _ (hb.trans T.radius)).2]
      exact hx _ hy
    have h₁ := (hc.contDiffAt.comp _ hi.2.1).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have h₂ := hg.comp _ (hi.2.2.1.of_le (by simp))
    exact (h₁.smul h₂).congr_of_eventuallyEq (across hd hD T hy hb _ _)
  exact (contDiffAt_const (c := (0:E N))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hm)

end Corner.Surface
