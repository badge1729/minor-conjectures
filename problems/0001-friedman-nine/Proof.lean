/-
Erich Friedman, Math Magic, October 2018. First nine-cell unknown shape.
https://erich-friedman.github.io/mathmagic/1018.html
Rows [a b . .], [c d . .], [. e f g], [. . h i]. Lean 4.34.1.
-/

-- Shift the natural parameter so that n = 0 gives the least member of this family.
theorem friedmanNineFamily (n : Nat) :
    let a := 567*(n*n) + 1086*n + 520
    let b := 27*n + 26
    let c := 126*(n*n) + 252*n + 126
    let d := 441*(n*n) + 861*n + 420
    let e := 6*n + 6
    let f := 378*(n*n) + 738*n + 360
    let g := 189*(n*n) + 369*n + 180
    let h := 189*(n*n) + 371*n + 182
    let i := 378*(n*n) + 742*n + 364
    0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g ∧ 0<h ∧ 0<i ∧
    [a,b,c,d,e,f,g,h,i].Nodup ∧
    a+b=c+d ∧ a+b=e+f+g ∧ a+b=h+i ∧
    a*c=b*d*e ∧ a*c=f*h ∧ a*c=g*i ∧
    a+b = 567*(n*n) + 1113*n + 546 := by
  dsimp
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · simp [List.nodup_cons] <;> omega
  · grind

theorem friedmanNineUnbounded (n : Nat) :
    ∃ a b c d e f g h i : Nat,
    0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g ∧ 0<h ∧ 0<i ∧
    [a,b,c,d,e,f,g,h,i].Nodup ∧
    a+b=c+d ∧ a+b=e+f+g ∧ a+b=h+i ∧
    a*c=b*d*e ∧ a*c=f*h ∧ a*c=g*i ∧ n < a+b := by
  have family := friedmanNineFamily n
  dsimp at family
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,nd,r2,r3,r4,p2,p3,p4,hs⟩ := family
  exact ⟨_,_,_,_,_,_,_,_,_,ha,hb,hc,hd,he,hf,hg,hh,hi,nd,r2,r3,r4,p2,p3,p4,by omega⟩

theorem nineDecomposition {S e f g h i : Nat} (hh : 0<h) (hi : 0<i)
    (hne : h≠i) (he : 0<e) (_hf : 0<f) (hg : 0<g)
    (hs : h+i=S) (hp : f*h=g*i) (hr : e+f+g=S) :
    ∃ l m t j n : Nat, 0<l ∧ 0<m ∧ l≠m ∧ Nat.Coprime l m ∧ 0<t ∧ 0<j ∧ 0<n ∧
      t=n+j ∧ h=t*l ∧ i=t*m ∧ f=n*m ∧ g=n*l ∧ e=j*(l+m) := by
  let t := Nat.gcd h i
  have ht : 0<t := Nat.gcd_pos_of_pos_left i hh
  obtain ⟨l, hl⟩ := Nat.gcd_dvd_left h i
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_right h i
  change h = t*l at hl
  change i = t*m at hm
  have hlp : 0<l := Nat.pos_of_mul_pos_left (hl ▸ hh : 0<t*l)
  have hmp : 0<m := Nat.pos_of_mul_pos_left (hm ▸ hi : 0<t*m)
  have hnm : l≠m := by intro hEq; rw [hEq] at hl; omega
  have cop : Nat.Coprime l m := by
    have heq : t = t*Nat.gcd l m := calc
      Nat.gcd h i = Nat.gcd (t*l) (t*m) := by rw [hl,hm]
      _ = _ := Nat.gcd_mul_left t l m
    exact Nat.eq_of_mul_eq_mul_left ht (by rw [Nat.mul_one]; exact heq.symm)
  have hfg : f*l = g*m := Nat.eq_of_mul_eq_mul_left ht (by
    rw [Nat.mul_left_comm t f, Nat.mul_left_comm t g, ← hl, ← hm, hp])
  obtain ⟨n,hn⟩ : l ∣ g := cop.dvd_of_dvd_mul_right (by rw [← hfg]; exact Nat.dvd_mul_left l f)
  have hg' : g=n*l := by rw [hn, Nat.mul_comm]
  have hn' : 0<n := Nat.pos_of_mul_pos_left (hn ▸ hg : 0<l*n)
  have hf' : f=n*m := Nat.eq_of_mul_eq_mul_right hlp (by rw [hfg, hg',Nat.mul_right_comm])
  have hS : t*(l+m)=S := by rw [Nat.mul_add, ← hl, ← hm, hs]
  have hS' : e+n*(l+m)=S := by rw [Nat.mul_add, ← hg', ← hf'];omega
  have hlt : n<t := Nat.lt_of_mul_lt_mul_right (show n*(l+m)<t*(l+m) by omega)
  refine ⟨l,m,t,t-n,n,hlp,hmp,hnm,cop,ht,by omega,hn',by omega,hl,hm,hf',hg',?_⟩
  rw [Nat.sub_mul]
  omega

theorem nineSumDivides {S a b c d e f g h i : Nat}
    (hs0 : 0<S) (hs : a+b=S) (hr : c+d=S) (he : e+f+g=S) (hi : h+i=S)
    (hp : a*c=b*d*e) (hf : a*c=f*h) (hg : a*c=g*i) :
    ∃ v : Nat, b*d=S*v ∧ b+d+e*v=S+v := by
  have h1 : S*(b+d)+b*d*e=S*S+b*d := by grind
  have h2 : S*(f*g)+b*d*e*e=S*(b*d*e) := by grind
  have h3 : S ∣ S*(f*g)+b*d*e*e := h2.symm ▸ Nat.dvd_mul_right _ _
  have h4 := (Nat.dvd_add_iff_right (Nat.dvd_mul_right S (f*g))).mpr h3
  have h5 : S ∣ S*(b+d)*e+b*d*e*e := Nat.dvd_add (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right S (b+d)) e) h4
  rw [← Nat.add_mul,h1,Nat.add_mul] at h5
  have h6 := (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right S S) e)).mpr h5
  have h7 := Nat.dvd_add (Nat.dvd_mul_right S (b+d)) h6
  rw [h1] at h7
  obtain ⟨v,hv⟩ := (Nat.dvd_add_iff_right (Nat.dvd_mul_right S S)).mpr h7
  exact ⟨v, hv, Nat.eq_of_mul_eq_mul_left (by omega : 0<S) (by grind)⟩

theorem nineScale {l m t j n v : Nat} (hl0 : 0<l) (ht : 0<t) (hcop : Nat.Coprime l m)
    (ha : n*m*(t*l) = t*(l+m)*v*(j*(l+m))) :
    ∃ N : Nat, n=(l+m)*(l+m)*N ∧ N*l*m=j*v := by
  have hl : Nat.Coprime (l+m) l := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.add_comm,Nat.gcd_add_self_left]
    exact hcop.symm
  have hm : Nat.Coprime (l+m) m := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_self_left]
    exact hcop
  have cp := hl.mul_right hm
  have hk : n*(l*m)=(l+m)*(l+m)*(j*v) := Nat.eq_of_mul_eq_mul_left ht (by grind)
  have dt := (cp.mul_left cp).dvd_of_dvd_mul_right (show (l+m)*(l+m) ∣ n*(l*m) from ⟨_,hk⟩)
  obtain ⟨N,hn⟩ := dt
  have hpos : 0<l+m := by omega
  exact ⟨N, hn, Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpos hpos) (by grind)⟩

theorem nineFinite :
    (List.range 16).all (fun L =>
      (List.range L).all (fun l =>
        let m := L-l
        l == 0 || l == m ||
        (List.range (255/(L*L)+1)).all (fun N =>
          let M := N*l*m
          (List.range (M+1)).all (fun j =>
            N == 0 || j == 0 || M%j != 0 ||
            let v := M/j
            let n := L*L*N
            let S := (n+j)*L
            let P := (n+j)*n*l*m
            let T := S+v-j*L*v
            let D := T*T-4*(S*v)
            (546 ≤ S && 65520 ≤ P) || Nat.sqrt D * Nat.sqrt D != D)))) = true := by
  decide +kernel

theorem nineSquare {b d S v : Nat} (hp : b*d=S*v) :
    let D := (b+d)*(b+d)-4*(S*v)
    Nat.sqrt D * Nat.sqrt D = D := by
  intro D
  have aux : ∃ x, D=x*x := by
    by_cases h : b ≤ d
    · refine ⟨d-b, ?_⟩
      have he : d = d-b+b := by omega
      have hh : (b+d)*(b+d)=(d-b)*(d-b)+4*(S*v) := by grind
      unfold D
      omega
    · refine ⟨b-d, ?_⟩
      have he : b = b-d+d := by omega
      have hh : (b+d)*(b+d)=(b-d)*(b-d)+4*(S*v) := by grind
      unfold D
      omega
  obtain ⟨x,hx⟩ := aux
  have h := Nat.lt_succ_sqrt D
  rw [hx] at h
  have hle := Nat.mul_self_lt_mul_self_iff.mp h
  rw [hx]
  exact Nat.le_antisymm (Nat.sqrt_le _) (Nat.mul_self_le_mul_self (by omega))

theorem nineBounds {l m n N j S b d v : Nat}
    (hl : 0<l) (hm : 0<m) (hne : l≠m) (hn : 0<n) (hj : 0<j) (hv : 0<v)
    (hN : n=(l+m)*(l+m)*N) (hM : N*l*m=j*v)
    (hS : S=(n+j)*(l+m)) (hp : b*d=S*v) (hr : b+d+j*(l+m)*v=S+v) :
    546 ≤ S ∧ 65520 ≤ (n+j)*n*l*m := by
  let L := l+m
  have hL : 3 ≤ L := by unfold L; omega
  have hN0 : 0<N := by
    cases N with
    | zero => simp at hN; omega
    | succ => omega
  by_cases hn' : 256 ≤ n
  · have h1 := Nat.mul_le_mul (show 256 ≤ n+j from by omega) hL
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 256 ≤ n+j from by omega) hn') hl) hm
    change S=(n+j)*L at hS
    omega
  have hL' : L < 16 := by
    have hh := Nat.mul_le_mul_left (L*L) hN0
    change n=L*L*N at hN
    exact Nat.mul_self_lt_mul_self_iff.mp (by omega)
  have hdiv : N ≤ 255/(L*L) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr
    rw [Nat.mul_comm]
    change n=L*L*N at hN
    omega
  have hj' : j ≤ N*l*m := by
    rw [hM]
    simpa using Nat.mul_le_mul_left j hv
  have a1 := List.all_eq_true.mp nineFinite L (List.mem_range.mpr hL')
  have a2 := List.all_eq_true.mp a1 l (List.mem_range.mpr (by unfold L; omega))
  have hm' : L-l=m := by unfold L; omega
  simp only [hm',Bool.or_eq_true,beq_iff_eq] at a2
  have a3 := List.all_eq_true.mp (a2.resolve_left (by omega)) N (List.mem_range.mpr (by omega))
  have a4 := List.all_eq_true.mp a3 j (List.mem_range.mpr (by omega))
  have hmod := Nat.mod_eq_zero_of_dvd (show j ∣ N*l*m from ⟨v,hM⟩)
  have hquot : N*l*m/j=v := by rw [hM,Nat.mul_comm j,Nat.mul_div_cancel _ hj]
  have hsum : S+v-j*L*v=b+d := by unfold L; omega
  change n=L*L*N at hN
  change S=(n+j)*L at hS
  simp only [hmod,hquot,← hN,← hS,hsum,nineSquare hp, Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at a4
  omega

theorem friedmanNineMinimum {a b c d e f g h i : Nat}
    (ha : 0<a) (hb : 0<b) (_hc : 0<c) (hd : 0<d)
    (he : 0<e) (hf : 0<f) (hg : 0<g) (hh : 0<h) (hi : 0<i)
    (hdist : [a,b,c,d,e,f,g,h,i].Nodup)
    (r₂ : a+b=c+d) (r₃ : a+b=e+f+g) (r₄ : a+b=h+i)
    (p₂ : a*c=b*d*e) (p₃ : a*c=f*h) (p₄ : a*c=g*i) :
    546 ≤ a+b ∧ 65520 ≤ a*c := by
  have hne : h≠i := by
    simp only [List.nodup_cons] at hdist
    exact fun eq => hdist.2.2.2.2.2.2.2.1 (by simp [eq])
  obtain ⟨v,hv,hr⟩ := nineSumDivides (by omega : 0<a+b) rfl r₂.symm r₃.symm r₄.symm p₂ p₃ p₄
  have hv0 : 0<v := by
    have hpos := Nat.mul_pos hb hd
    rw [hv] at hpos
    cases v <;> simp_all only [Nat.mul_zero, Nat.lt_irrefl, Nat.zero_lt_succ]
  obtain ⟨l,m,t,j,n,hl,hm,hne',hcop,ht,hj,hn,ht',hh',hi',hf',hg',he'⟩ :=
    nineDecomposition hh hi hne he hf hg r₄.symm (p₃.symm.trans p₄) r₃.symm
  have hs : a+b=t*(l+m) := by rw [r₄,hh',hi',Nat.mul_add]
  have scale : n*m*(t*l) = t*(l+m)*v*(j*(l+m)) := by
    rw [← hf',← hh',← p₃,p₂,← he',hv,hs]
  obtain ⟨N,hN,hM⟩ := nineScale hl ht hcop scale
  rw [he'] at hr
  rw [ht'] at hs
  have hp : a*c=(n+j)*n*l*m := by rw [p₃,hf',hh',ht']; ac_rfl
  rw [hp]
  exact nineBounds hl hm hne' hn hj hv0 hN hM hs hv hr

theorem friedmanNine :
  (∃ a b c d e f g h i : Nat,
      0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g ∧ 0<h ∧ 0<i ∧
      [a,b,c,d,e,f,g,h,i].Nodup ∧
      a+b=c+d ∧ a+b=e+f+g ∧ a+b=h+i ∧
      a*c=b*d*e ∧ a*c=f*h ∧ a*c=g*i ∧
      a+b=546 ∧ a*c=65520) ∧
    (∀ a b c d e f g h i : Nat,
      0<a → 0<b → 0<c → 0<d → 0<e → 0<f → 0<g → 0<h → 0<i →
      [a,b,c,d,e,f,g,h,i].Nodup →
      a+b=c+d → a+b=e+f+g → a+b=h+i →
      a*c=b*d*e → a*c=f*h → a*c=g*i →
      546 ≤ a+b ∧ 65520 ≤ a*c) ∧
    (∀ n : Nat, ∃ a b c d e f g h i : Nat,
      0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g ∧ 0<h ∧ 0<i ∧
      [a,b,c,d,e,f,g,h,i].Nodup ∧
      a+b=c+d ∧ a+b=e+f+g ∧ a+b=h+i ∧
      a*c=b*d*e ∧ a*c=f*h ∧ a*c=g*i ∧ n < a+b) := by
  refine ⟨?_, ?_, friedmanNineUnbounded⟩
  · exact ⟨520,26,126,420,6,360,180,182,364,by decide⟩
  · intro a b c d e f g h i
    exact friedmanNineMinimum

#print axioms friedmanNine
