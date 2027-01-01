module
public import Resonant.PulseRoot.Accuracy
public import Resonant.Locality.Speed

@[expose] public noncomputable section
namespace Corner.PulseRoot
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Corner.Germ Corner.Separation
variable {ι : Type} {R : Regime ι} {n k i j : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ c ε b y x Y P W : ℝ}
variable {φ ψ g : Field N} {u v w : X B}
variable (s : Ready B d U χ H L T δ β c t)
include s

lemma inside (hy : Y^2 = -χ.m t) : |Y| < H^β := by
  have he : |χ.m t| < (H^β)^2/2 := by rw [s.complete.minimum]; exact s.inside.bound
  apply (sq_lt_sq₀ (abs_nonneg _) s.inside.radius.le).mp
  rw [sq_abs,hy]
  exact (neg_le_abs _).trans_lt (he.trans (half_lt_self (sq_pos_of_pos s.inside.radius)))

lemma normalized (hy : Y^2 = -χ.m t) :
    (Y / spanD B χ δ t)^2 = -(ScalarModel.form (X B)).value (parD B d U χ H δ t) := by
  rw [div_pow,hy,s.complete.minimum,ScalarModel.minimum,Morse.bottom,neg_div,
    mul_div_cancel_left₀ _ (pow_ne_zero _ s.inside.vertical.ne')]

omit s in
def back (B : Base N) (d : Data N) (U : Family N) (χ : RealChart N)
    (H δ t Y : ℝ) :=
  (ScalarModel.form (X B)).back (parD B d U χ H δ t) (δ^5) (spanD B χ δ t) Y

lemma preimage (hy : |Y| ≤ H^β) :
    |back B d U χ H δ t Y| < H^T ∧ χ.Y t (back B d U χ H δ t Y) = Y := by
  have hl := s.inside.line Y hy
  exact ⟨hl.preimage,(s.complete.coord _ hl.preimage.le).trans
    (hl.recover s.inside.horizontal s.inside.vertical)⟩

lemma lift_eq (hy : |Y| ≤ H^β) :
    Same d (χ.u t Y) (lift U (timeH H t) (χ.w t (back B d U χ H δ t Y))) := by
  obtain ⟨hx,he⟩ := preimage s hy
  have hu := (s.slice.graph hx.le).2.2.2.2.2.2.2.2.2.2
  rwa [he] at hu

omit s in
lemma only_same (he : Same d φ ψ) (ho : OnlyLevel d h ψ b x) : OnlyLevel d h φ b x := by
  obtain ⟨⟨⟨g,hg⟩,hc,hn⟩,hb,hj⟩ := ho
  have hu : Same d ψ φ := fun _ hx => (he hx).symm
  refine ⟨⟨⟨g,Locality.mode_same hu hg⟩,Locality.count_same hu hc,?_⟩,
    hb,Locality.count_same hu hj⟩
  rintro y ⟨v,hv⟩
  exact hn _ ⟨v,Locality.mode_same he hv⟩

lemma level (hy : |Y| ≤ H^β) :
    OnlyLevel d (timeH H t) (χ.u t Y) (H^L/3) ((completeChart B d U χ H δ).μ t Y) :=
  only_same (lift_eq s hy) (s.complete.eigen _ hy)

lemma separation (hm : χ.m t < 0) :
    let σ := completeChart B d U χ H δ
    (σ.separation t)^2 = -16*σ.normalized t := by
  have ht := s.complete.minimum
  rw [ht] at hm
  have he := s.inside.separation s.par hm
  dsimp only [ScalarChart.separation,ScalarChart.normalized,completeChart,finish]
  rw [ht]
  exact he


end Corner.PulseRoot
