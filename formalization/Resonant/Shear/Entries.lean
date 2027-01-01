module
public import Resonant.Shear.Global

@[expose] public noncomputable section
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}


theorem entries {d₀ : Data 2} {D : Set (Corner.E 2)}
    (hv : Calibrated v) (hd : Geometry d₀) (hD : Label d₀ D) (hm : PlaneModel v d₀ D M)
    (hs : S.L.potential = v.lower) (i j : Axis) : Expansion S M i j := by
  obtain ⟨hl,e,he,hu⟩ := matrix_lin hv hd hD hm i j
  have hc := Poly.bdd (Band.cutoff (frame hm.1))
  refine ⟨Poly.global (F := fun p => leading M p i j) hl,local_error ?_ ?_,local_error ?_ ?_⟩
  · refine ⟨_,hc.mul (hl.add (Poly.time.mul he)),?_⟩
    filter_upwards [Band.pos,hu] with q hx hy
    rw [restore hs M q i j hx,hy]
    ring
  · filter_upwards [valid hm.1] with _ ha _ hp
    exact outside ha S hp i j
  · refine ⟨_,hc.mul he,?_⟩
    filter_upwards [Band.pos,hu] with q hx hy
    rw [restore hs M q i j hx,hy]
    ring
  filter_upwards [valid hm.1] with h ha p hp
  rw [outside ha S hp i j,ha.off (le_of_not_ge hp),mul_zero,zero_mul,sub_zero]

lemma Expansion.weighted (H : Expansion S M I J) (hm : ModelSmooth M)
    (hf : Decay.Exponential f) (hc : Continuous f) (j : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p : Plane, width p ^ j *
      |(normalized S M I J h p - h * leading M p I J) * f p.1| ≤ C * h^2 := by
  obtain ⟨n,A,hA,h₁⟩ := H.leading_bound
  obtain ⟨m,B,hB,h₂⟩ := H.second
  obtain ⟨L,hL,h₃⟩ := cutoff_tail hm hf hc 1 (n+j)
  let P := fun z : ℝ => (1+|z|)^(m+j)
  have hP : PolynomialGrowth P := ⟨1,one_pos,m+j,fun z => by
    simp [P,abs_of_nonneg (show 0 ≤ (1+|z|)^(m+j) by positivity)]⟩
  have hp : Continuous P := by unfold P; fun_prop
  obtain ⟨D,hD,h₄⟩ := (hf.swap hP).bounded (hp.mul hc)
  refine ⟨B*D + A*L,by positivity,?_⟩
  filter_upwards [h₂,h₃,self_mem_nhdsWithin] with h hh ht hx p
  have hw := width_pos p
  have hz : 0 < h := hx
  have h₅ : width p ^ (m+j) * |f p.1| ≤ D := by
    have hu := h₄ p.1
    change |width p ^ (m+j) * f p.1| ≤ _ at hu
    rwa [abs_mul,abs_of_pos (by positivity)] at hu
  have h₆ := ht p
  rw [pow_add,pow_one] at h₆
  rw [pow_add] at h₅
  let l := leading M p I J
  let s := switch M h p.1
  let a := normalized S M I J h p
  have he : (a-h*l)*f p.1 = (a-h*s*l)*f p.1 + h*l*((s-1)*f p.1) := by ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)).trans ?_
  rw [mul_add,add_mul (B*D),abs_mul,abs_mul (h*l),abs_mul,abs_of_pos hz]
  apply add_le_add
  · have hu := mul_le_mul_of_nonneg_right (hh p) (mul_nonneg (pow_pos hw j).le (abs_nonneg (f p.1)))
    linarith only [hu,mul_le_mul_of_nonneg_left h₅ (show 0 ≤ B*h^2 by positivity)]
  have hu := mul_le_mul_of_nonneg_right (h₁ p)
    (show 0 ≤ width p^j*h*|(s-1)*f p.1| by positivity)
  dsimp [l,s,a] at *
  linarith only [hu,mul_le_mul_of_nonneg_left h₆ (show 0 ≤ h*A by positivity)]


end Corner.Shear
