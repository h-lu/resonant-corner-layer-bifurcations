module
public import Resonant.Roam.Bounds
public import Resonant.MeanZoom.Wall

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {Λ : ι → Set (E N)} {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}


open RefBuild
variable {χ : Line} {β : ℝ} {z ν : E N}

lemma outside_gap (hs : SmoothCompactData S) :
    ∃ C > 0, ∀ d ∈ S, ∀ x ∈ d.closed \ d.strip, C ≤ |d.q x| := by
  obtain ⟨r,hr,hr'⟩ := hs.2.1
  obtain ⟨C,hC,h⟩ := Mobile.away hs hr
  refine ⟨C,hC,fun d hd x hx => le_of_not_gt fun he => hx.2 ?_⟩
  obtain ⟨T⟩ := collar (hs.1 _ hd)
  have hh := (h d hd x hx.1 he.le).trans_le (hr' _ hd).1
  obtain ⟨_,_,_,hy,he,hr,_⟩ := T.local_info _ (hh.trans T.radius)
  exact ⟨_,hy,_,abs_lt.mp (hr.trans_lt hh),he⟩

lemma wall_gap (hs : SmoothCompactData S) :
    ∃ C > 0, ∀ d ∈ S, ∀ x ∈ frontier d.Ω, C ≤ |d.q x| := by
  obtain ⟨C,hC,h⟩ := outside_gap hs
  refine ⟨C,hC,fun d hd x hx => h d hd x ⟨frontier_subset_closure hx,?_⟩⟩
  rintro ⟨y,hy,t,ht,rfl⟩
  have hg := hs.1 _ hd
  rw [hg.isOpen.frontier_eq] at hx
  exact hx.2 (Mobile.ball_inside hg hy (abs_lt.mpr ht)
    (mem_closedBall.mpr (tube_distance hg hy t).le))

lemma abs_derivative (f : Field N) (hc : ContinuousAt f x) (hx : f x ≠ 0) :
    ‖fderiv ℝ (fun y => |f y|) x‖ = ‖fderiv ℝ f x‖ := by
  rcases lt_or_gt_of_ne hx with h|h
  · have he : (fun y => |f y|) =ᶠ[𝓝 x] -f :=
      (hc.eventually (Iio_mem_nhds h)).mono fun _ hi => abs_of_neg hi
    rw [he.fderiv_eq,fderiv_neg,norm_neg]
  have he : (fun y => |f y|) =ᶠ[𝓝 x] f :=
    (hc.eventually (Ioi_mem_nhds h)).mono fun _ hi => abs_of_pos hi
  rw [he.fderiv_eq]

lemma slope_bound (hs : SmoothCompactData S) :
    ∃ A > 0, ∀ d ∈ S, ∀ z ∈ frontier d.Ω, ∀ ν, Outward d.Ω z ν →
      |fderiv ℝ d.m z ν / RefBuild.rate d z| ≤ A := by
  obtain ⟨C,hC,hp⟩ := Mobile.means hs 1
  obtain ⟨K,hK,hq⟩ := Mobile.gaps hs 1
  obtain ⟨L,hL,h⟩ := wall_gap hs
  refine ⟨(C+K)/Real.sqrt (2*L),by positivity,fun d hd z hz ν hn => ?_⟩
  have hg := hs.1 _ hd
  have hx := frontier_subset_closure hz
  have he := normal_length hg hz hn
  have hi := hp _ hd z hx
  have hj := hq _ hd z hx
  rw [norm_iteratedFDeriv_one] at hi hj
  have ht : Smooth (off d) d.q := fun _ hx => hg.gap_smooth _ hx.1
  have hf : Smooth (off d) (fun x => |d.q x|) := off_abs ht (fun _ hx => hx.2)
  have hb : ‖fderiv ℝ d.m z‖ ≤ C+K := by
    change ‖fderiv ℝ (fun x => d.p x + |d.q x|) z‖ ≤ _
    rw [fderiv_fun_add ((hg.mean_smooth _ hx).differentiableAt (by simp))
      ((hf _ (wall_off hg hz)).differentiableAt (by simp))]
    apply (norm_add_le _ _).trans
    rw [abs_derivative d.q (hg.gap_smooth _ hx).continuousAt (wall_off hg hz).2]
    exact add_le_add hi hj
  rw [abs_div,abs_of_pos ((rate_pos hg).2 _ (wall_off hg hz)),← Real.norm_eq_abs]
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [he,mul_one]; exact hb)
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h _ hd _ hz) (by norm_num))

lemma wall_bound (hS : SmoothCompactData S) (hc : Cut χ β) :
    ∃ A > 0, ∀ d ∈ S, ∀ z ∈ frontier d.Ω, ∀ ν, Outward d.Ω z ν → ∀ s ∈ Ico 0 β,
      ∀ t ∈ Ioc (0:ℝ) 1, |boundaryTerm d χ t z ν s| ≤ A*t := by
  obtain ⟨K,hK,hb⟩ := slope_bound hS
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := 0) (b := β)).exists_bound_of_continuousOn
    hc.2.1.continuous.continuousOn
  refine ⟨(|L|+1)*K,by positivity,fun d hp z hz ν hn s hs t ht => ?_⟩
  have hχ : |χ s| ≤ |L|+1 := ((hL _ ⟨hs.1,hs.2.le⟩).trans
    (le_abs_self _)).trans (le_add_of_nonneg_right zero_le_one)
  have hε : t^(3/2:ℝ) ≤ t := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num : (1:ℝ) ≤ 3/2)
  have ht' := ht.1
  unfold boundaryTerm
  dsimp only
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < t^(3/2:ℝ)),
    abs_of_pos (Real.exp_pos _)]
  have hd := hS.1 _ hp
  have hq := (rate_pos hd).2 z (wall_off hd hz)
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hq.le) hs.1) (by positivity)))).trans ?_
  rw [mul_comm _ t,← mul_assoc]
  exact mul_le_mul (mul_le_mul hε hχ (abs_nonneg _) ht.1.le) (hb _ hp _ hz _ hn)
    (abs_nonneg _) (by positivity)

lemma remainder_small (hC : 0 < C) (ht : t ∈ Ioc (0:ℝ) 1) (q : ℝ) :
    C*t^3/(t+|q|) ≤ C*t := by
  have hp := ht.1
  rw [div_le_iff₀ (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [pow_succ, mul_comm (t^2)]
  exact mul_le_mul_of_nonneg_left ((sq_le ht.1.le ht.2).trans
    (le_add_of_nonneg_right (abs_nonneg _))) ht.1.le

end Corner.Roam
