module
public import Resonant.Roam.Window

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
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}


namespace Window
variable (W : Window l P a h)
include W

lemma derivative (hc : Limited l c) (e : E N) :
    BoundedJets l (sample a h c (fun i => Flatten.D (P i).q e)) := by
  obtain ⟨S,hs,hp⟩ := W.stream
  obtain ⟨C,hc,hC⟩ := hc.bounded
  let L : (E N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  have hm : ∀ᶠ i in l, Smooth (P i).closed (fun x => Flatten.D (P i).q e x) :=
    hp.mono fun i hi x hx => D_inf ((hs.1 _ hi).gap_smooth x hx) e
  have hn (j : ℕ) : ∃ K > 0, ∀ᶠ i in l, ∀ x ∈ (P i).closed,
      ‖iteratedFDeriv ℝ j (Flatten.D (P i).q e) x‖ ≤ K := by
    obtain ⟨K,hK,hb⟩ := Mobile.gaps hs (j+1)
    refine ⟨‖L‖*K+1,by positivity,?_⟩
    filter_upwards [hp] with i hi x hx
    change ‖iteratedFDeriv ℝ j (L ∘ fderiv ℝ (P i).q) x‖ ≤ _
    rw [L.iteratedFDeriv_comp_left (((hs.1 _ hi).gap_smooth x hx).fderiv_right
      (m := ∞) (by simp)) (by simp)]
    apply (L.norm_compContinuousMultilinearMap_le _).trans
    rw [norm_iteratedFDeriv_fderiv]
    exact (mul_le_mul_of_nonneg_left (hb _ hi x hx) (norm_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)
  have hb : Bdd l (sample a h c (fun i => Flatten.D (P i).q e)) := by
    intro R
    obtain ⟨K,hK,hb⟩ := hn 0
    refine ⟨C*K,by positivity,?_⟩
    filter_upwards [hC,hb,W.inside R] with i hi hh ha x hx
    rw [sample,zoom,abs_mul]
    exact mul_le_mul hi (by simpa [Real.norm_eq_abs] using hh _ (subset_closure (ha x hx)))
      (abs_nonneg _) hc.le
  refine ⟨W.local_reg _ (hm.mono fun _ hi _ hx => hi _ (subset_closure hx)),fun n => ?_⟩
  cases n with
  | zero => exact hb
  | succ n =>
    refine ⟨hb,fun v => ?_⟩
    rw [sample_diff]
    have he : SmallJets l P (fun i => c i*h i) (diff (fun i => Flatten.D (P i).q e) v) := by
      let J : (E N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      refine ⟨hm.mono fun _ hi _ hx => D_inf (hi _ hx) _,fun j ε hε => ?_⟩
      obtain ⟨K,hK,hb⟩ := hn (j+1)
      have hu : Tendsto (fun i => C * |h i| * (‖J‖*K)) l (𝓝 0) := by
        simpa using (W.zero.abs.const_mul C).mul_const (‖J‖*K)
      filter_upwards [hm,hC,hb,hu.eventually (Iic_mem_nhds hε)] with i hi hh hn hu x hx
      change |c i*h i| * ‖iteratedFDeriv ℝ j (J ∘ fderiv ℝ (Flatten.D (P i).q e)) x‖ ≤ _
      rw [abs_mul,J.iteratedFDeriv_comp_left ((hi x hx).fderiv_right (m := ∞) (by simp)) (by simp)]
      apply le_trans _ (show C * |h i| * (‖J‖*K) ≤ ε from hu)
      apply mul_le_mul (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) _ (norm_nonneg _) (by positivity)
      apply (J.norm_compContinuousMultilinearMap_le _).trans
      rw [norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_left (hn _ hx) (norm_nonneg _)
    exact (he.sample_jets W).2 n

lemma oscillation (hc : Limited l (fun i => c i*h i))
    (h0 : Limited l (fun i => c i*(P i).q (a i))) :
    BoundedJets l (sample a h c (fun i => (P i).q)) := by
  obtain ⟨S,hs,hp⟩ := W.stream
  let T := sample a h c (fun i => (P i).q)
  have hl : Local l T := W.local_reg _ (hp.mono fun _ hi _ hx =>
    (hs.1 _ hi).gap_smooth _ (subset_closure hx))
  have hb : Bdd l T := by
    obtain ⟨C,hc',hC⟩ := hc.bounded
    obtain ⟨D,hd,hD⟩ := h0.bounded
    obtain ⟨K,_,hK⟩ := Mobile.gaps hs 1
    intro R
    refine ⟨C*(|K|+1)*|R|+D,by positivity,?_⟩
    filter_upwards [W.inside |R|,hD,hC,hl |R|,hp] with i hi ha hc ht hiP x hx
    have he : ‖T i x - T i 0‖ ≤ C*(|K|+1)*‖x-0‖ := by
      apply (convex_closedBall (0:E N) |R|).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z hz => (ht _ (mem_closedBall_zero_iff.mp hz)).differentiableAt (by simp)) _
        (mem_closedBall_self (abs_nonneg R)) (mem_closedBall_zero_iff.mpr (hx.trans (le_abs_self R)))
      intro z hz
      have he := hK _ hiP _ (subset_closure (hi z (mem_closedBall_zero_iff.mp hz)))
      rw [norm_iteratedFDeriv_one] at he
      unfold T sample
      rw [fd_mul,fd_zoom,smul_smul,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hc (he.trans (by linarith [le_abs_self K])) (norm_nonneg _) hc'.le
    rw [sub_zero,Real.norm_eq_abs] at he
    have hT : T i 0 = c i*(P i).q (a i) := by simp [T,sample,zoom]
    have he' := he.trans (mul_le_mul_of_nonneg_left (hx.trans (le_abs_self R)) (by positivity))
    exact (abs_le.mpr (by rw [hT] at he'; constructor <;> linarith [abs_le.mp he',abs_le.mp ha]))
  refine ⟨hl,fun n => ?_⟩
  cases n with
  | zero => exact hb
  | succ n =>
    refine ⟨hb,fun v => ?_⟩
    rw [sample_diff]
    exact (W.derivative hc v).2 n

end Window

end Corner.Roam
