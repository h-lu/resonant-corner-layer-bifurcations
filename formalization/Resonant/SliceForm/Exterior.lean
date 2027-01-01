module
public import Resonant.SliceForm.Lower

@[expose] public noncomputable section
namespace Corner.SliceForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}

lemma band_eq (hd : Geometry d) (T : Collar d) :
    RefBuild.band d = d.tube d.surface (window d) := by
  ext x
  constructor
  · intro hx
    have ht := (T.local_info x (RefBuild.band_region T hx)).2.2.2
    exact ⟨T.π x,ht.1,T.ρ x,abs_le.mp (ht.2.2.1.trans_le hx.2),ht.2.1⟩
  · rintro ⟨y,hy,r,hr,rfl⟩
    exact RefBuild.at_band hd T hy (abs_le.mpr hr)

lemma off (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hx : x ∉ RefBuild.band d) : rest T D v χ h ψ =ᶠ[𝓝 x] ψ := by
  filter_upwards [(RefBuild.band_compact hd).isClosed.isOpen_compl.eventually_mem hx] with z hz
  have ht : z ∉ d.tube D (window d) := by
    rintro ⟨y,hy,r,hr,rfl⟩
    exact hz (RefBuild.at_band hd T (hl.1 hy) (abs_le.mpr hr))
  rw [rest,Pi.sub_apply,Compression.project,lift_out T ht,sub_zero]

lemma exterior_potential (hs : Counting.Lower d U c C h) (hb : Virial.Bounds T B)
    (ht : h * (B*(C+2)) ≤ c) (hx : x ∈ d.closed) (ho : x ∉ RefBuild.band d) :
    2 ≤ Z d U h x := by
  have hh := hs.pos
  have hc := hs.small
  have hC := hs.large
  have he := hb.far _ hx ho
  have hi : C+2 ≤ c * (|d.q x|/h) := by
    rw [← mul_div_assoc,le_div_iff₀ hh]
    calc
      _ ≤ (C+2)*h*(B * |d.q x|) := le_mul_of_one_le_right (by positivity) he
      _ = h * (B*(C+2)) * |d.q x| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  refine le_trans ?_ (hs.low _ hx)
  unfold weight
  linarith only [hi,hc]

lemma exterior (hs : Counting.Lower d U c C h) (hb : Virial.Bounds T B)
    (ht : h * (B*(C+2)) ≤ c) (hl : Label d D) (he : l ≤ 1) (hδ : δ ≤ 1)
    (hx : x ∈ d.closed) (ho : x ∉ RefBuild.band d) :
    let u := rest T D v χ h ψ
    δ * (u x)^2 ≤ Virial.weak d U h l ψ u x := by
  intro u
  have hu : u =ᶠ[𝓝 x] ψ := off hs.geom T hl ho
  have hg : gradient u x = gradient ψ x := by rw [gradient,gradient,hu.fderiv_eq]
  have hp := exterior_potential hs hb ht hx ho
  rw [Virial.weak,hu.eq_of_nhds,hg,real_inner_self_eq_norm_sq,mul_assoc (Z .. - l),← sq]
  exact (mul_le_mul_of_nonneg_right (show δ ≤ Z d U h x - l by linarith)
    (sq_nonneg _)).trans (le_add_of_nonneg_left (by positivity))



lemma combine (hd : Geometry d) (T : Collar d) (hp : ContinuousOn p d.closed)
    (hi : ∀ y ∈ d.surface, 0 ≤ slice d y p)
    (ho : ∀ x ∈ d.closed, x ∉ RefBuild.band d → 0 ≤ p x) :
    0 ≤ ∫ x in d.Ω, p x := by
  have hb : RefBuild.band d ⊆ d.Ω :=
    fun x hx => (T.local_info x (RefBuild.band_region T hx)).1
  have ht : 0 ≤ ∫ x in RefBuild.band d, p x := by
    have hu := hp.mono (hb.trans subset_closure)
    rw [band_eq hd T] at hu ⊢
    rw [Tube.integral (I := window d) hd T hd.surface_compact Subset.rfl isCompact_Icc (fun _ hr => short T hr) hu]
    exact setIntegral_nonneg hd.surface_compact.measurableSet hi
  have hm := (RefBuild.band_compact hd).measurableSet
  have hs : 0 ≤ ∫ x in d.Ω \ RefBuild.band d, p x :=
    setIntegral_nonneg (hd.isOpen.measurableSet.diff hm) (fun _ hx => ho _ (subset_closure hx.1) hx.2)
  rw [setIntegral_sdiff hm (Counting.int hd hp) hb] at hs
  exact ht.trans (sub_nonneg.mp hs)


end Corner.SliceForm
