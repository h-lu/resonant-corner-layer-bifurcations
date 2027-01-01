module
public import Resonant.GridSign.Compare

@[expose] public noncomputable section
namespace Corner.GridSign
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 420000
open Centers (admissible)
open ModeRank (level grid Listed)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {n m i j k : ℕ} {σ τ : Bool} {z : ℤ × ℤ}
  {h ρ a b c t u x y r s A C K D R ε : ℝ}

structure Shell (v : Normal) (M : Cylinder) (L : Levels) (K h : ℝ) : Prop where
  pos : 0 < Real.sqrt v.a
  rho : 0 < M.ρ
  size : 0 < K
  spec : Listed v M L h
  sign : ∀ n m, admissible M m →
    |h*rad M.ρ n m - Real.sqrt v.a| ≤ (K+(M.ρ+1))*h →
    ∀ σ, (h*rad M.ρ n m ≤ Real.sqrt v.a-K*h → L h n m σ < 0) ∧
      (Real.sqrt v.a+K*h ≤ h*rad M.ρ n m → 0 < L h n m σ)

lemma tiny (b : ℝ) (hc : 0 < c) : ∀ᶠ h in 𝓝[>] (0:ℝ), b*h ≤ c := by
  have ht : Tendsto (fun h => b*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := b)).mul Azimuth.small
  exact ht.eventually (ge_mem_nhds hc)

lemma shell (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ) :
    ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Shell v M L K h := by
  obtain ⟨he,_,c,hc,C,_,ε,hε,p,_,hl,_⟩ := hw
  have ha := Real.sqrt_pos.mpr hv.a_pos
  let K := (|shift v M| + 2)/Real.sqrt v.a
  have hk : 0 < K := by unfold K; positivity
  have hb : K * Real.sqrt v.a = |shift v M|+2 := div_mul_cancel₀ _ ha.ne'
  let D := K+(M.ρ+1)
  refine ⟨K,hk,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε,Azimuth.exact_levels hv hm he,Strip.valid hm,
    tiny D one_pos,tiny C one_pos,tiny (D*(2*Real.sqrt v.a+1)+|shift v M|) hc]
    with h hh ho hd ht hC hu
  refine ⟨ha,hm.1,hk,⟨hh.1,Azimuth.spectrum hv hd,ho⟩,?_⟩
  intro n m hm' hr σ
  have hx := mul_nonneg hh.1.le (nonneg M.ρ n m)
  have hn : NearEnergy v M L c h n m := ⟨hm',.inl (by
    rw [formula hv]; exact near ha hh.1 hx hr ht hu)⟩
  have hi := (hl h hh).1.2.2 n m hn σ
  rw [formula hv] at hi
  exact ⟨negative ha hh.1 hx hk hb hC hi, positive ha hh.1 hx hk hb hC hi⟩

lemma Shell.inside (H : Shell v M L K h) (hm : admissible M m)
    (hr : rad M.ρ n m ≤ Real.sqrt v.a/h-K) (σ : Bool) : L h n m σ < 0 := by
  obtain ⟨i,hi,hl,hu⟩ := inner_point H.rho hr
  have hp := H.spec.pos
  have ha := (le_div_iff₀ hp).mp (show rad M.ρ i m+K ≤ Real.sqrt v.a/h by linarith)
  have hb := (div_lt_iff₀ hp).mp (show Real.sqrt v.a/h < rad M.ρ i m+(M.ρ+1)+K by linarith)
  apply (ordered H.spec.exact hi le_rfl σ).trans_lt
  have he : |h*rad M.ρ i m - Real.sqrt v.a| ≤ (K+(M.ρ+1))*h := by
    rw [abs_le]
    constructor
    · linarith
    nlinarith [H.size,H.rho]
  exact (H.sign i m hm he σ).1 (by linarith)

lemma Shell.outside (H : Shell v M L K h) (hm : admissible M m)
    (hr : Real.sqrt v.a/h+K ≤ rad M.ρ n m) (σ : Bool) : 0 < L h n m σ := by
  have hp := H.spec.pos
  obtain ⟨i,hi,j,hj,hl,hu⟩ := outer_point H.rho (add_pos (div_pos H.pos hp) H.size) hr
  have hm' : admissible M j := hm.imp_right fun he => by omega
  have ha := (le_div_iff₀ hp).mp (show rad M.ρ i j - K - (M.ρ+1) ≤ Real.sqrt v.a/h by linarith)
  have hb := (div_le_iff₀ hp).mp (show Real.sqrt v.a/h ≤ rad M.ρ i j - K by linarith)
  apply lt_of_lt_of_le _ (ordered H.spec.exact hi hj σ)
  have he : |h*rad M.ρ i j - Real.sqrt v.a| ≤ (K+(M.ρ+1))*h := by
    rw [abs_le]
    constructor
    · nlinarith [H.size,H.rho]
    linarith
  exact (H.sign i j hm' he σ).2 (by linarith)

lemma Shell.grid_in (H : Shell v M L K h) (hm : admissible M z.2.natAbs)
    (hz : ‖point M.ρ z‖ ≤ Real.sqrt v.a/h-K) : z ∈ grid M L h (Iio 0) :=
  ⟨hm,H.inside hm (by rwa [signed]) _⟩

lemma Shell.grid_out (H : Shell v M L K h) (hz : z ∈ grid M L h (Iio 0)) :
    ‖point M.ρ z‖ < Real.sqrt v.a/h+K := by
  rw [← signed]
  exact lt_of_not_ge fun hn => (H.outside hz.1 hn (decide (0 < z.1))).not_gt hz.2

end Corner.GridSign
