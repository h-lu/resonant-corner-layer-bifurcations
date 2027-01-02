module
public import Resonant.Mobile.Expense

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
variable {ι : Type} {l : Filter ι} {P Q : ι → E N → E N} {X : ι → E N}
  {B : ι → Data N}
open Physical Outside
open Locality

lemma gap_upper (hs : SmoothCompactData S) :
    ∃ C > 0, ∀ d ∈ S, ∀ D, Label d D → ∀ r < d.r₀,
      ∀ x ∈ strip d D r, |d.q x| ≤ C*r := by
  obtain ⟨C,hC,h⟩ := gaps hs 1
  refine ⟨C,hC,?_⟩
  rintro d hd D hD r hr _ ⟨y,hy,t,ht,rfl⟩
  have h₀ := hD.1 hy
  have h₁ := abs_le.mpr ht
  have hi := (ball_inside (hs.1 _ hd) h₀ hr).trans subset_closure
  have hx : d.atR y t ∈ closedBall y r := by rwa [mem_closedBall,tube_distance (hs.1 _ hd) h₀]
  have he := (convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := d.q) (fun _ hz => ((hs.1 _ hd).gap_smooth _ (hi hz)).differentiableAt
      (by simp)) (C := C) (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact h d hd z (hi hz))
    (mem_closedBall_self ((abs_nonneg _).trans h₁)) hx
  rw [h₀.2,sub_zero,Real.norm_eq_abs,← dist_eq_norm,tube_distance (hs.1 _ hd) h₀] at he
  exact he.trans (mul_le_mul_of_nonneg_left h₁ hC.le)

lemma coord_dist (hd : Geometry d) (hD : Label d D) (T : Collar d)
    (hr : r < d.r₀) (hx : x ∈ strip d D r) : |T.ρ x| = infDist x d.surface := by
  have hi : infDist x d.surface < T.R := by
    obtain ⟨y,hy,t,ht,rfl⟩ := hx
    have he : dist (d.atR y t) y < T.R :=
      (tube_distance hd (hD.1 hy) t).trans_lt ((abs_le.mpr ht).trans_lt (hr.trans T.radius))
    exact (infDist_le_dist_of_mem (hD.1 hy)).trans_lt he
  exact (T.local_info x hi).2.2.2.2.2.1

lemma strip_bound (hd : Geometry d) (hx : x ∈ strip d d.surface r) :
    infDist x d.surface ≤ r := by
  obtain ⟨y,hy,t,ht,rfl⟩ := hx
  exact (infDist_le_dist_of_mem hy).trans ((tube_distance hd hy t).trans_le (abs_le.mpr ht))

lemma gap_lower (hs : SmoothCompactData S) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D →
      ∀ b < d.r₀, ∀ x ∈ strip d D b, x ∉ coreTube d D h → c*Real.sqrt h ≤ |d.q x| := by
  obtain ⟨b,hb,C,hC,h⟩ := thin hs
  let c := min C b⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht d hd D hD r hr x hx hn
  apply le_of_not_gt
  intro he
  obtain ⟨T⟩ := collar (hs.1 _ hd)
  obtain ⟨hx',hy,_⟩ := strip_coord T hD hr hx
  have hi : |d.q x| ≤ C := he.le.trans ((mul_le_of_le_one_right hc.le (Real.sqrt_le_one.mpr ht.2.le)).trans
    (min_le_left ..))
  have hj : b*|d.q x| < Real.sqrt t := by
    rw [← lt_inv_mul_iff₀ hb]
    exact he.trans_le (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg _))
  have hk := h d hd x (subset_closure (strip_domain (hs.1 _ hd) hD hr hx)) hi
  have h₀ := coord_dist (hs.1 _ hd) hD T hr hx
  have h₁ := (strip_bound (hs.1 _ hd) hk).trans hj.le
  exact hn ⟨_,hy,_,abs_le.mp (h₀.trans_le h₁),hx'⟩

end Corner.Mobile
