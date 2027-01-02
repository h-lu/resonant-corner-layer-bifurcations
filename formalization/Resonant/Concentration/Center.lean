module
public import Resonant.Concentration.Choose

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}
open Physical Counting
variable {c A B : ℝ}

theorem choose_center (hd : Geometry d) (hr : 0 < r) :
    ∃ L > 0, ∃ M > 0, ∃ R > 0, ∀ y ∈ d.closed, closedBall y (2*r) ⊆ d.Ω →
      ∀ h, h ≤ r → ∀ U c C, Lower d U c C h → ∀ a ≤ 1, ∀ φ, Mode d h (U h) a φ →
      φ y ≠ 0 → ∃ x ∈ d.closed, φ x ≠ 0 ∧ Z d U h x ≤ R ∧ Growth d h φ M x ∧
        price (offset h y x) * |φ y| ≤ L * |φ x| := by
  obtain ⟨L,hL,hl⟩ := remote hd hr
  let D := cost N 1
  have hp : 0 < D := cost_pos N 1
  let R := 1+D*D*(2*N)
  have hR : 1 ≤ R := by unfold R; simp only [le_add_iff_nonneg_right]; positivity
  refine ⟨max L (D*D),lt_max_of_lt_left hL,max 1 (D*(D*D)),lt_max_of_lt_left one_pos,
    R,one_pos.trans_le hR,fun y hy hs h hh U c C p a ha φ hm hv => ?_⟩
  obtain ⟨x,hx,hv',hx',hg⟩ := first hd hm.1 p.pos hy hv
  rcases le_total (dist x y) r with ht|ht
  · have hi : closedBall x h ⊆ d.Ω := by
      intro z hz
      apply hs
      rw [mem_closedBall]
      linarith [mem_closedBall.mp hz,dist_triangle z x y]
    obtain ⟨z,hz,hw,he,hq⟩ := peak_value p hm hv' hi hg hp
    refine ⟨x+h • z,subset_closure hw,abs_pos.mp ((abs_pos.mpr hv').trans_le he),
      hq.trans (add_le_add ha le_rfl), (hg.shift hp hz he).mono (le_max_right ..),?_⟩
    rw [step p.pos]
    refine (mul_le_mul_of_nonneg_right (price_step hz _) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_max_right ..) (hx'.trans he)
      (mul_nonneg (price_pos _).le (abs_nonneg _)) (le_max_of_le_left hL.le)
  obtain ⟨z,hz,hmax⟩ := hd.compact.exists_isMaxOn ⟨y,hy⟩ (cont hm.1).abs
  have hyz : φ z ≠ 0 := abs_pos.mp ((abs_pos.mpr hv).trans_le (hmax hy))
  obtain ⟨hq,ht'⟩ := global_peak p hm hz hyz (fun _ hw => hmax hw)
  refine ⟨z,hz,hyz,hq.trans (ha.trans hR),ht'.mono (le_max_left ..),?_⟩
  refine (mul_le_mul_of_nonneg_right (hl h p.pos x hx y hy ht z hz) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (le_max_left ..) (hx'.trans (hmax hx))
    (mul_nonneg (price_pos _).le (abs_nonneg _)) (le_max_of_le_left hL.le)

lemma gap_le (p : Lower d U c C h) (hx : x ∈ d.closed)
    (hb : Z d U h x ≤ R) : |d.q x / h| ≤ (R+C)/c := by
  rw [abs_div,abs_of_pos p.pos,le_div_iff₀' p.small]
  have ht := (p.low x hx).trans hb
  rw [weight,mul_add,mul_one] at ht
  linarith [p.small]

end Corner.Concentration
