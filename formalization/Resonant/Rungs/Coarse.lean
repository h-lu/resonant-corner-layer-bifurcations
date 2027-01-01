module
public import Resonant.Rungs.Window
public import Resonant.Band.Uniform

@[expose] public noncomputable section
namespace Corner.Rungs
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}


lemma windows (hv : Calibrated v) (hm : ModelSmooth M) (hl : Enumerates v M L)
    (hb : Band.Tube v M) (G : Ground v S γ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Window v S M L γ h (C * Trial.rate h) := by
  obtain ⟨C,hC,hr⟩ := small hm (hb.small hv hm G.potential)
  have hh := Trial.small.const_mul C
  rw [mul_zero] at hh
  have hx := hh.mul_const (radius S γ)
  rw [zero_mul] at hx
  have hy : Tendsto (fun h : ℝ => |h * avg (betaZero v M)|) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (ht.mul_const (avg (betaZero v M))).abs
  have hp : 0 < γ/8 := div_pos G.pos (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [valid hm,hr,hh.eventually (ge_mem_nhds zero_lt_one),
    hx.eventually (ge_mem_nhds hp),hy.eventually (ge_mem_nhds hp),hl]
    with h hd he ha hb hc ho
  exact ⟨G,hd,he,ha,hb,hc,ho⟩

lemma Window.both (D : Window v S M L γ h δ) (hc : c ≤ γ/8)
    (hn : NearEnergy v M L c h n m) (s : Bool) :
    |L h n m s - cell v M h n m| ≤ δ * radius S γ := by
  apply close D.rel D.tiny D.ground (right_mem_Icc.mpr zero_le_one) (D.read n m s)
  exact (abs_le.mp (D.near hc hn)).2.trans (by linarith only [D.ground.pos])

theorem coarse (hv : Calibrated v) (hm : ModelSmooth M) (hl : Enumerates v M L)
    (hb : Band.Tube v M) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, NearEnergy v M L c h n m →
      ∀ s, |L h n m s - waveCompare v M h n m| ≤ C * Trial.rate h := by
  obtain ⟨S,hs⟩ := scale hv.lower
  obtain ⟨γ,G⟩ := ground hv hs
  obtain ⟨C,hC,hw⟩ := windows hv hm hl hb G
  have hp := radius_pos G
  refine ⟨γ/8,div_pos G.pos (by norm_num),C*radius S γ + |avg (betaZero v M)|,by positivity,?_⟩
  filter_upwards [hw] with h D n m hn s
  change |L h n m s - (cell v M h n m + h * avg (betaZero v M))| ≤ _
  rw [← sub_sub]
  refine (abs_sub _ _).trans ((add_le_add (D.both le_rfl hn s) le_rfl).trans ?_)
  rw [abs_mul,abs_of_pos D.valid.hp]
  linarith only [mul_le_mul_of_nonneg_right (Trial.le_rate D.valid.hp.le)
    (abs_nonneg (avg (betaZero v M)))]


end Corner.Rungs
