module
public import Resonant.ScaledLine.Bounds

@[expose] public noncomputable section
namespace Corner.ScaledLine
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k : ℕ} {v : Normal} {R : Family N} {a b c s r t h : ℝ}
  {i j : Bool} {f g u w : Line} {U V W : ℝ → Line} {K S : Set ℝ}
open Velocity

lemma Tracks.add (hU : Tracks i K U f) (hV : Tracks i K V g) :
    Tracks i K (fun h s => U h s + V h s) (fun s => f s + g s) := by
  obtain ⟨hc,P,hP,hf,hu⟩ := hU
  obtain ⟨hd,Q,hQ,hg,hv⟩ := hV
  refine ⟨hc.add hd,_,hP.add hQ,fun s => (abs_add_le _ _).trans (add_le_add (hf s) (hg s)),?_⟩
  filter_upwards [hu,hv] with h hu hv s hs
  rw [add_sub_add_comm,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hu _ hs) (hv _ hs))

lemma Tracks.neg (hU : Tracks i K U f) :
    Tracks i K (fun h s => -U h s) (fun s => -f s) := by
  obtain ⟨hc,P,hP,hf,hu⟩ := hU
  refine ⟨hc.neg,_,hP,fun s => (abs_neg _).trans_le (hf s),?_⟩
  filter_upwards [hu] with h hh s hs
  rw [neg_sub_neg,abs_sub_comm]
  exact hh s hs

lemma Tracks.sub (hU : Tracks i K U f) (hV : Tracks i K V g) :
    Tracks i K (fun h s => U h s - V h s) (fun s => f s - g s) :=
  by simpa only [sub_eq_add_neg] using hU.add hV.neg

lemma prod_est (ha : |a| ≤ r) (hb : |b| ≤ t) (hh : 0 < h) (hm : h ≤ 1)
    {x y : ℝ} (hx : |x-a| ≤ h*r) (hy : |y-b| ≤ h*t) :
    |x*y-a*b| ≤ h * (3*(r*t)) := by
  have hr := (abs_nonneg _).trans ha
  have ht := (abs_nonneg _).trans hb
  have h₁ := mul_le_mul hx hb (abs_nonneg _) (mul_nonneg hh.le hr)
  have h₂ := mul_le_mul ha hy (abs_nonneg _) hr
  have h₃ := mul_le_mul hx (hy.trans (mul_le_of_le_one_left ht hm)) (abs_nonneg _) (mul_nonneg hh.le hr)
  rw [show x*y-a*b = (x-a)*b + a*(y-b) + (x-a)*(y-b) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  linarith only [h₁,h₂,h₃]

lemma Tracks.mul (hU : Tracks i K U f) (hV : Tracks j K V g) :
    Tracks (i || j) K (fun h s => U h s * V h s) (fun s => f s * g s) := by
  obtain ⟨hc,P,hP,hf,hu⟩ := hU
  obtain ⟨hd,Q,hQ,hg,hv⟩ := hV
  have hPQ := hP.mul hQ
  have hm : Envelope (i || j) (fun s => 3*(P s*Q s)) :=
    (Envelope.const (show (0:ℝ) ≤ 3 by norm_num)).mul hPQ
  refine ⟨hc.mul hd,_,hm,fun s => ?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (hf _) (hg _) (abs_nonneg _) (hP.basic.pos s)).trans
      (le_mul_of_one_le_left (hPQ.basic.pos _) (by norm_num))
  filter_upwards [hu,hv,RefBuild.small] with h hu hv hh s hs
  exact prod_est (hf _) (hg _) hh.1 hh.2.le (hu _ hs) (hv _ hs)

lemma Tracks.restrict (hU : Tracks i K U f) (hS : S ⊆ K) : Tracks i S U f := by
  obtain ⟨hc,P,hP,hf,hu⟩ := hU
  exact ⟨hc,P,hP,hf,hu.mono fun _ hh _ hs => hh _ (hS hs)⟩

lemma Tracks.congr (hU : Tracks i K U f)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s, h*s ∈ K → V h s = U h s) : Tracks i K V f := by
  obtain ⟨hc,P,hP,hf,hu⟩ := hU
  refine ⟨hc,P,hP,hf,?_⟩
  filter_upwards [hu,he] with h hh he s hs
  rw [he s hs]
  exact hh s hs

end Corner.ScaledLine
