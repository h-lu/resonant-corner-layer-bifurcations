module
public import Resonant.Physical.Coordinates

/-! The implicit graph of the boundary, with zero derivative in aligned
coordinates. Positivity picks out the inside in a whole neighbourhood. -/
@[expose] public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N n : ℕ} {q : Model n → ℝ}

def straighten (q : Model n → ℝ) (z : Model n) : Model n :=
  z + (q z - z.fst) • axis n

@[simp] lemma straighten_fst (q : Model n → ℝ) (z : Model n) :
    (straighten q z).fst = q z := by simp [straighten]

@[simp] lemma straighten_snd (q : Model n → ℝ) (z : Model n) :
    (straighten q z).snd = z.snd := by simp [straighten]

lemma dist_vertical (a b : Model n) (h : a.snd = b.snd) :
    dist a b = |a.fst-b.fst| := by
  rw [dist_eq_norm,WithLp.prod_norm_eq_of_L2]
  simp [h,Real.sqrt_sq_eq_abs]

lemma order_vertical (hq : ContDiffAt ℝ ∞ q 0) (hd : HasFDerivAt q (vertical n) 0) :
    ∃ S ∈ 𝓝 (0 : Model n), ∀ a ∈ S, ∀ b ∈ S, a.snd = b.snd →
      (q a < q b ↔ a.fst < b.fst) := by
  let G : Model n → ℝ := q - vertical n
  have hg : ContDiffAt ℝ 1 G 0 := (hq.of_le (by simp)).sub (vertical n).contDiff.contDiffAt
  have hz : fderiv ℝ G 0 = 0 := (hd.sub (vertical n).hasFDerivAt).fderiv.trans (sub_self _)
  obtain ⟨S,hs,hl⟩ := hg.exists_lipschitzOnWith_of_nnNorm_lt (1/2)
    (by rw [hz,nnNorm_zero]; norm_num)
  refine ⟨S,hs,fun a ha b hb he => ?_⟩
  have hh := hl.dist_le_mul a ha b hb
  rw [dist_vertical _ _ he,Real.dist_eq] at hh
  norm_num [G] at hh
  rcases le_total a.fst b.fst with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
    constructor <;> intro h' <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh
    constructor <;> intro h' <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

lemma graph_of_submersion (hq : ContDiffAt ℝ ∞ q 0) (hz : q 0 = 0)
    (hd : HasFDerivAt q (vertical n) 0) :
    ∃ φ : E n → ℝ, φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧ fderiv ℝ φ 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0 : Model n), 0 < q z ↔ φ z.snd < z.fst := by
  let F := straighten q
  have hf : ContDiffAt ℝ ∞ F 0 :=
    contDiffAt_id.add ((hq.sub (vertical n).contDiff.contDiffAt).smul contDiffAt_const)
  have h₀ : F 0 = 0 := by simp [F,straighten,hz]
  let I := ContinuousLinearEquiv.refl ℝ (Model n)
  have hdF : HasFDerivAt F (I : Model n →L[ℝ] Model n) 0 := by
    have hh := (hasFDerivAt_id (𝕜 := ℝ) (0 : Model n)).add
      ((hd.sub (vertical n).hasFDerivAt).smul_const (axis n))
    simp only [sub_self,ContinuousLinearMap.zero_smulRight,add_zero] at hh
    exact hh
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  let g := hf.localInverse hdF hne
  have hg : ContDiffAt ℝ ∞ g 0 := h₀ ▸ hf.to_localInverse hdF hne
  have hg₀ : g 0 = 0 := by
    have h : g (F 0) = 0 := hf.localInverse_apply_image hdF hne
    rwa [h₀] at h
  have hg' : HasFDerivAt g (I : Model n →L[ℝ] Model n) 0 := by
    have h : HasFDerivAt g (I : Model n →L[ℝ] Model n) (F 0) :=
      (hf.hasStrictFDerivAt hdF hne).to_localInverse.hasFDerivAt
    rwa [h₀] at h
  have hr : ∀ᶠ z in 𝓝 0, F (g z) = z := by
    have h : ∀ᶠ z in 𝓝 (F 0), F (g z) = z :=
      (hf.hasStrictFDerivAt hdF hne).eventually_right_inverse
    rwa [h₀] at h
  let φ (x : E n) := vertical n (g (includeH n x))
  have hg'' : HasFDerivAt g (I : Model n →L[ℝ] Model n) (includeH n 0) := by simpa
  refine ⟨φ,by simp [φ,hg₀],(vertical n).contDiff.contDiffAt.comp 0
    ((show ContDiffAt ℝ ∞ g (includeH n 0) by simpa).comp 0
      (includeH n).contDiff.contDiffAt),?_,?_⟩
  · have hh := (vertical n).hasFDerivAt.comp 0 (hg''.comp 0 (includeH n).hasFDerivAt)
    exact hh.fderiv.trans (by ext; simp [I])
  · obtain ⟨S,hS,horder⟩ := order_vertical hq hd
    have ht : Tendsto (fun z : Model n => includeH n z.snd) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using ((includeH n).continuous.comp (horizontal n).continuous).tendsto 0
    have ht' : Tendsto g (𝓝 0) (𝓝 0) := by simpa [hg₀] using hg.continuousAt.tendsto
    filter_upwards [ht.eventually hr,hS,(ht'.comp ht) hS] with z he hzS hmem
    let w := g (includeH n z.snd)
    have hw : q w = 0 := by
      rw [← straighten_fst q w]
      exact (congrArg WithLp.fst he).trans (includeH_fst _)
    have hw' : w.snd = z.snd := by
      rw [← straighten_snd q]
      exact (congrArg WithLp.snd he).trans (includeH_snd _)
    have hh := horder w hmem z hzS hw'
    rw [hw] at hh
    exact hh

lemma defining_graph (e : E N ≃ₗᵢ[ℝ] Model n) {Ω : Set (E N)} {x v : E N}
    (ho : Outward Ω x v) :
    ∃ (A : E N ≃ᵃⁱ[ℝ] Model n) (φ : E n → ℝ), A x = 0 ∧
      A.symm (axis n) = -v+x ∧ φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧ fderiv ℝ φ 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0 : Model n), A.symm z ∈ Ω ↔ φ z.snd < z.fst := by
  obtain ⟨A,q,hA,hA',hq,hz,hd,hmem⟩ := normalized e ho
  obtain ⟨φ,hφ,hφ',hφ₀,hg⟩ := graph_of_submersion hq hz hd
  exact ⟨A,φ,hA,hA',hφ,hφ',hφ₀,(hmem.and hg).mono fun _ h => h.1.trans h.2⟩

end Corner.Physical
