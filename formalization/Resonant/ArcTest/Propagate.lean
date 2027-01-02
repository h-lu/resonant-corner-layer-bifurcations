module
public import Resonant.ArcTest.Vanishing

@[expose] public noncomputable section
namespace Corner.ArcTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace 
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Meridian (positive)
open AngularCut AngularLimit
variable {d g φ : ℝ → ℂ} {F G : Line}
  {a b c x y z t r s l m p q ε δ C L R T : ℝ} {u : ℂ}

def Spreads (d : ℝ → ℂ) (s : ℝ) :=
  ∀ x ∈ Ioo 0 period, mid-s ≤ x → x ≤ mid+s → d x = 0

lemma advance (H : Law C d) (hs : Short C r) (hr : r ≤ s)
    (hz : Spreads d s) : Spreads d (s+r/2) := by
  have ht := hs.pos
  have hp := hs.inside
  have hmid : mid = period/2 := rfl
  intro x hx h₀ h₁
  obtain ⟨hx,hx'⟩ := hx
  rcases lt_or_ge x (mid-s) with h|h
  · obtain ⟨a,ha,hb⟩ := exists_between (lt_min hx ht)
    have hu := lt_min_iff.mp hb
    let p := x+5*r/8
    let q := x+7*r/8
    have hp : d p = 0 := by
      unfold p
      exact hz _ (by constructor <;> linarith) (by linarith) (by linarith)
    have hq : d q = 0 := by
      unfold q
      exact hz _ (by constructor <;> linarith) (by linarith) (by linarith)
    refine local_zero H hs.nonneg (a := x-a) (b := x+r) (by linarith) (by linarith)
      ?_ ?_ hp hq ?_ x (by constructor <;> linarith)
    · unfold p; constructor <;> linarith
    · unfold q; constructor <;> linarith
    apply hs.gap (by linarith) (by linarith)
    unfold q p
    linarith
  rcases le_or_gt x (mid+s) with hh|hh
  · exact hz x ⟨hx,hx'⟩ h hh
  obtain ⟨b,ha,hb⟩ := exists_between (lt_min (sub_pos.mpr hx') ht)
  have hu := lt_min_iff.mp hb
  let p := x-7*r/8
  let q := x-5*r/8
  have hp : d p = 0 := by
    unfold p
    exact hz _ (by constructor <;> linarith) (by linarith) (by linarith)
  have hq : d q = 0 := by
    unfold q
    exact hz _ (by constructor <;> linarith) (by linarith) (by linarith)
  refine local_zero H hs.nonneg (a := x-r) (b := x+b) (by linarith) (by linarith)
    ?_ ?_ hp hq ?_ x (by constructor <;> linarith)
  · unfold p; constructor <;> linarith
  · unfold q; constructor <;> linarith
  apply hs.gap (by linarith) (by linarith)
  unfold q p
  linarith

lemma vanishes (H : Law C d) (hs : Short C r) (hp : d (left r) = 0) (hq : d (right r) = 0) :
    ∀ x ∈ arc, d x = 0 := by
  have hr := hs.pos
  have he (n : ℕ) : Spreads d (r+n*(r/2)) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact fun x _ hx hy => start H hs hp hq x ⟨hx,hy⟩
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact advance H hs (le_add_of_nonneg_right (by positivity)) ih
  obtain ⟨n,hn⟩ := exists_nat_gt (period/(r/2))
  rw [div_lt_iff₀ (half_pos hr)] at hn
  have ht : EqOn d (fun _ => 0) (Ioo 0 period) := by
    intro x hx
    exact he n x hx (by unfold mid; linarith [hx.1,positive]) (by unfold mid; linarith [hx.2,positive])
  have hu := ht.closure H.1 continuous_const
  rw [closure_Ioo positive.ne] at hu
  exact fun x hx => hu hx

end Corner.ArcTest
