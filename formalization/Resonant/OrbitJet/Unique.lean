module
public import Resonant.OrbitJet.Limit

@[expose] public noncomputable section
namespace Corner.OrbitJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Outside Zoom Locality Flatten
variable {N i j k n : ℕ} {x y z : E N} {d : Data N} {D : Set (E N)}
  {f p : Field N} {U V : Family N} {W : Coeff N} {v : Normal}
  {a b c h t s r K : ℝ} {g : E N ≃ₗᵢ[ℝ] E N}
  {ι : Type} {l : Filter ι} {τ : ι → ℝ} {X : ι → E N}

namespace Action
variable (H : Action d D g)
include H

lemma ode (hd : Geometry d) (hD : Label d D) (hy : y ∈ d.surface) (hu : Reference v d D U)
    (hw : Expansion v d D U W) (ih : ∀ i < k, ∀ z ∈ d.surface, W i z = W i (g z)) (s : ℝ) :
    iteratedDeriv 2 (W k y - W k (g y)) s = 2*W₀ v d D y s * (W k y - W k (g y)) s := by
  have hg : ContDiff ℝ 2 (W k y - W k (g y)) := (order_bound hw hy k).1.sub (order_bound hw (H.surface hy) k).1
  let ν := d.normal y
  let z := s • ν
  have hn : ‖ν‖ = 1 := normal_norm hd hy
  have ht := H.limiting hd hD hy hu hw ih
    (tendsto_fst (f := 𝓝[>] (0:ℝ)) (g := 𝓝 z)) tendsto_snd
  have hl := lap_limit (F := difference d d U (pull U g) k y) (hf := hg.comp (height ν).contDiff)
    (fun _ => H.expansion hd hy hw ih tendsto_fst tendsto_snd) ht.1 ht.2
  change Lap (fun x => (W k y - W k (g y)) (height ν x)) (s • ν) =
    2 * W₀ v d D y (height ν (s • ν)) * (W k y - W k (g y)) (height ν (s • ν)) at hl
  rwa [line_lap hg hn,map_smul,height_one hn,smul_eq_mul,mul_one] at hl

theorem coefficients (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hu : Reference v d D U) (hw : Expansion v d D U W) :
    ∀ k, ∀ y ∈ d.surface, W k y = W k (g y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy
    obtain ⟨h₁,h₂⟩ := order_bound hw hy k
    obtain ⟨h₃,h₄⟩ := order_bound hw (H.surface hy) k
    obtain ⟨hr,hr',_⟩ := root_laws (hd.positive _ hy)
    let a := if y ∈ D then v.lower else v.upper
    have hm : Matched a ∧ NormalODE.RegularShift a 0 := by
      unfold a
      split
      · exact ⟨hv.lower,hv.no_zero⟩
      exact ⟨hv.upper,NormalODE.upper_regular hv⟩
    let w := NormalODE.scaled a (d.κ y ^ (1/3:ℝ))
    have he : W₀ v d D y = w := by
      rw [W_value hd hD hy,← hr']
      rfl
    refine NormalODE.solve_tilt hr hm.1 hm.2 (f := Corner.A w (W k (g y)))
      h₁ h₂ (fun s => ?_) h₃ h₄ (fun _ => rfl)
    apply sub_eq_zero.mp
    change Corner.A w (W k y) s - Corner.A w (W k (g y)) s = 0
    rw [← A_sub w h₁ h₃,Corner.A,H.ode hd hD hy hu hw ih,he,neg_add_cancel]

end Action

lemma inner (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hu : Reference v d D U) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ g, Action d D g → ∀ x ∈ coreTube d d.surface h,
      |Z d U h x - Z d U h (g x)| ≤ h^n := by
  obtain ⟨W,hw⟩ := hu.2.2.2.1
  filter_upwards [adjusted_bound hw (n+1),
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with h ha hh g H x hx
  obtain ⟨y,hy,r,hr,rfl⟩ := hx
  let s := r / h
  have he : h*s = r := mul_div_cancel₀ _ hh.1.ne'
  rw [← he,H.move]
  have hs : |h*s| ≤ Real.sqrt h := he.symm ▸ abs_le.mpr hr
  obtain ⟨h₁,_⟩ := ha _ hy _ hs
  obtain ⟨h₂,_⟩ := ha _ (H.surface hy) _ hs
  have hc : ∀ k, jetError d U W k h y s - jetError d U W k h (g y) s =
      Z d U h (d.atR y (h*s)) - Z d U h (d.atR (g y) (h*s)) := by
    intro k
    simp only [jetError,H.coefficients hv hd hD hu hw _ _ hy,sub_sub_sub_cancel_right]
  rw [← hc (2*(n+1+2))]
  refine (abs_sub ..).trans ((add_le_add h₁ h₂).trans ?_)
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_left hh.2.le (pow_nonneg hh.1.le n)]

end Corner.OrbitJet
