module
public import Resonant.PulseScale.Zone

@[expose] public noncomputable section
namespace Corner.PulseScale
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open  RefBuild NormalODE
variable {N i j k n l : ℕ} {d : Data N} {x y z : E N} {v : Normal}
  {D E' K O S : Set (E N)} {p q ρ φ : Field N} {A B W : Coeff N}
  {U V F : Family N} {h t a b s r : ℝ} {χ χb : Line}
  {Y Z : E N → Line}
variable {f g u w : Family N} {o : Option (Fin N)} {c C : ℝ} {m : ℤ}
open Outside Physical PulseBase
variable {T : Collar d} {L : Layout d}

def shift (d : Data N) (U : Family N) := U - fixed d.p - fixed d.q

lemma tail (hw : Tube v d D T W) (hd : Geometry d) (m : ℤ) :
    NormalODE.Symbol (region T) 1 m (W 0 - coeff (ratio T) * time (E N)) := by
  have hr : Reg (region T) (coeff (ratio T)) := fun x hx s =>
    (ratio_smooth hd T _ hx).comp (f := Prod.fst) (x,s) contDiffAt_fst
  apply (hw.tails 1 (Or.inr rfl) m).agree (region_open T) (Or.inr rfl)
    (((hw.bound 0) 1 (Or.inr rfl)).reg.sub (hr.mul (time_bound (region_open T) (Or.inr rfl)).reg))
  filter_upwards [eventually_gt_atTop (2:ℝ)] with t ht x _
  simp [model,cap,time,step_high _ ht.le]

lemma Zone.at_unit (hz : Zone T K) (hy : NormalODE.Symbol (region T) 1 0 Y) :
    Slow K T.ρ 0 (fun h => sample T.ρ h Y) := by
  have he := scan_slow (region_open T) hz.inside hz.compact (coord_smooth T) one_pos hz.sign hy
  rw [Int.cast_zero,mul_zero] at he
  apply he.congr (near_on (subset_univ _) isOpen_univ ?_)
  intro h _ x _
  simp [scan]

lemma Zone.base (hz : Zone T K) (hd : Geometry d) (hw : Tube v d D T W) :
    Slow K T.ρ 1 (shift d (RefBuild.inside d T.ρ W 0)) := by
  have ht := (of_est (id_est K 0)).times (hz.at_unit (tail hw hd 0)) hz.size
    (c := 1) (by norm_num)
  apply ht.congr (near_on hz.inside (region_open T) ?_)
  intro h hh x hx
  simp [shift,RefBuild.inside,innerSum,trunc,RefBuild.value,fixed,sample,coeff,time,ratio_mul hd hx]
  field_simp

lemma Zone.truncate (hz : Zone T K) (hd : Geometry d) (hw : Tube v d D T W) (l : ℕ) :
    Slow K T.ρ 1 (shift d (RefBuild.inside d T.ρ W l)) := by
  induction l with
  | zero => exact hz.base hd hw
  | succ l ih =>
    have hv := hz.at_unit (((hw.bound (l+1)).mono (idx_succ l)) 1 (Or.inr rfl))
    have hu := (of_est (pow_est K 0 (l+1))).times hv hz.size (c := 0) (by positivity)
    have ht := (of_est (id_est K 0)).times hu hz.size (c := 1) (by norm_num)
    apply (ih.add ht hz.size).congr (near_on (subset_univ _) isOpen_univ ?_)
    intro h hh x hx
    simp only [shift,RefBuild.inside,innerSum,trunc,RefBuild.value,sample,Pi.mul_apply,Pi.add_apply,
      Pi.sub_apply,Finset.sum_range_succ (n := l+1)]
    ring

lemma Zone.summed (hz : Zone T K) (hd : Geometry d) (hw : Tube v d D T W)
    (hu : Preliminary d T W U) : Slow K T.ρ 1 (shift d U) := by
  intro n
  obtain ⟨l,hl⟩ := exists_nat_gt (1+n*expo)
  have hs := of_stage (ρ := T.ρ) (FiniteMean.remove_loss (((hu.inner l).restrict hz.band) n)
    (b := 1) (by linarith))
  have he := hs.add (hz.truncate hd hw l n) hz.size
  unfold shift at *
  rwa [show U - RefBuild.inside d T.ρ W l +
    (RefBuild.inside d T.ρ W l - fixed d.p - fixed d.q) = U - fixed d.p - fixed d.q by abel] at he

def defect (d : Data N) (U : Family N) := (fun _ _ => (2:ℝ)) * shift d U - fun h _ => 2*h

lemma Zone.defect (hz : Zone T K) (hd : Geometry d) (hw : Tube v d D T W)
    (hu : Preliminary d T W U) : Slow K T.ρ 1 (PulseScale.defect d U) := by
  have he := (of_est (const_est K 0 2)).times (hz.summed hd hw hu) hz.size
    (c := 1) (by norm_num)
  exact he.sub (of_est ((const_est K 0 2).times (id_est K 0) (by norm_num))) hz.size


end Corner.PulseScale
