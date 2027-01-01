module
public import Resonant.ShapeZone.Flight

@[expose] public noncomputable section
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (Ready)
variable {B : Block v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
open ShapeBox (Hub moved shift shift_zero)
variable {y : Hub} {w : ι → Hub} {f : ι → Wave}

structure Core (v : Normal) (I : Set ℝ) (γ : ℝ) (d : ι → ℝ)
    (R : Regime ι) (N M : ι → ℕ) : Prop where
  shape : ∀ᶠ i in R.l, d i ∈ I
  bound : ∀ᶠ i in R.l, PairResolvent.center v (d i) (R.h i) (N i) (M i) ≤ γ/8
  high : ∀ᶠ i in R.l, High (R.h i) (N i)

lemma core (H : Ready B K S γ C ε) (hi : I ⊆ K) (hc : c ≤ γ/16)
    (hd : ∀ᶠ i in R.l, d i ∈ I)
    (he : ∀ᶠ i in R.l, NearEnergy v (B.Y (d i)) (B.levels (d i)) c (R.h i) (N i) (M i))
    (hn : ∀ᶠ i in R.l, High (R.h i) (N i)) : Core v I γ d R N M := by
  let A := ShapeSpeed.majorant v S γ C C
  have ht : Tendsto (fun i => A * (R.h i)^2) R.l (𝓝 0) := by
    simpa using (R.zero.pow 2).const_mul A
  refine ⟨hd,?_,hn⟩
  filter_upwards [hd,he,R.down.eventually (Ioo_mem_nhdsGT H.interval.positive),
    ht.eventually (ge_mem_nhds (div_pos H.ground.pos (by norm_num : (0:ℝ)<16)))] with i hr he hh ht
  have hb := H.level (show c ≤ γ/8 by linarith only [H.ground.pos,hc]) (hi hr) hh he
  change Rungs.cell v (B.Y (d i)) (R.h i) (N i) (M i) ≤ γ/8
  rw [← compare_eq (B.beta (interior_subset (H.inside (hi hr))))]
  rcases he.2 with hf|⟨s,hs⟩
  · linarith only [hc,H.ground.pos,(abs_le.mp hf).2]
  unfold A at ht
  linarith only [(abs_le.mp (hb s)).1,(abs_le.mp hs).2,hc,ht]

lemma Core.zone (Z : Core v I γ d R N M) (hi : I ⊆ K) (hg : 0 < γ) :
    Zone v K γ d R N M := by
  refine ⟨Z.shape.mono fun _ hi' => hi hi',Z.bound.mono fun _ h => h.trans (by linarith),?_⟩
  filter_upwards [Z.high] with i hn
  exact le_trans hn (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))

def drift (d : ι → ℝ) (w : ι → Hub) (i : ι) := d i * Real.exp (w i).1.2

lemma drift_inside (hk : IsCompact I) (hi : I ⊆ interior K)
    (hd : ∀ᶠ i in R.l, d i ∈ I) (hw : Tendsto w R.l (𝓝 0)) :
    ∀ᶠ i in R.l, drift d w i ∈ K := by
  have ht : ∀ᶠ s in 𝓝 (0:ℝ), ∀ ρ ∈ I, ρ * Real.exp s ∈ K := by
    apply hk.eventually_forall_of_forall_eventually
    intro ρ hr
    have he : Continuous (fun p : Plane => p.2 * Real.exp p.1) :=
      continuous_snd.mul continuous_fst.rexp
    apply (he.tendsto (0,ρ)).eventually
    simp only [Real.exp_zero,mul_one]
    exact mem_interior_iff_mem_nhds.mp (hi hr)
  filter_upwards [hd,hw.fst_nhds.snd_nhds.eventually ht] with i hi ht
  exact ht _ hi

def factor (p : Plane) := max ((Real.exp p.1 * Real.exp p.2)^2) ((Real.exp p.1)^2)

lemma drift_bound (hb : PairResolvent.center v ρ h n m ≤ γ/8) (p : Plane) :
    PairResolvent.center v (ρ * Real.exp p.2) (timeH h p.1) n m ≤
      factor p * (v.a + γ/8) - v.a := by
  unfold PairResolvent.center at hb ⊢
  have hk : (h*ρ*n)^2 + (h*m)^2 ≤ v.a + γ/8 := by linarith only [hb]
  have hp : 0 ≤ factor p := by unfold factor; positivity
  rw [timeH,le_sub_iff_add_le]
  apply le_trans _ (mul_le_mul_of_nonneg_left hk hp)
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left ((Real.exp p.1 * Real.exp p.2)^2)
    ((Real.exp p.1)^2)) (sq_nonneg (h*ρ*n))
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right ((Real.exp p.1 * Real.exp p.2)^2)
    ((Real.exp p.1)^2)) (sq_nonneg (h*m))
  rw [mul_add]
  calc
    _ = (Real.exp p.1 * Real.exp p.2)^2*(h*ρ*n)^2 + (Real.exp p.1)^2*(h*m)^2 := by ring
    _ ≤ _ := add_le_add h₁ h₂

lemma time_zero (hw : Tendsto w R.l (𝓝 0)) : Tendsto (fun i => (w i).1.1) R.l (𝓝 0) :=
  hw.fst_nhds.fst_nhds

lemma Core.shifted (Z : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (hg : 0 < γ) (hw : Tendsto w R.l (𝓝 0)) :
    Zone v K γ (drift d w) (Isolate.move (time_zero hw)) N M := by
  have hc : Continuous factor := by unfold factor; fun_prop
  have ht : Tendsto (fun i => factor (w i).1 * (v.a + γ/8) - v.a) R.l (𝓝 (γ/8)) := by
    simpa [factor] using
      (((hc.tendsto 0).comp hw.fst_nhds).mul_const (v.a + γ/8)).sub_const v.a
  refine ⟨drift_inside hk hi Z.shape hw,?_,?_⟩
  · filter_upwards [Z.bound,ht.eventually (ge_mem_nhds (by linarith : γ/8 < γ/4))]
      with i hb he
    exact (drift_bound hb (w i).1).trans he
  have hs : Tendsto (fun i => Real.exp (w i).1.1 ^ (-1/3:ℝ)) R.l (𝓝 1) := by
    simpa using (time_zero hw).rexp.rpow_const (p := (-1/3:ℝ)) (Or.inl (Real.exp_pos _).ne')
  filter_upwards [Z.high,R.pos,hs.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<2))] with i hn hh hs
  change (R.h i * Real.exp (w i).1.1)^(-1/3:ℝ) ≤ _
  rw [Real.mul_rpow hh.le (Real.exp_pos _).le,mul_comm]
  exact mul_le_mul hs hn (by positivity) (by norm_num)

end Corner.ShapeZone
