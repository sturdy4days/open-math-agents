namespace UnitChain

def fee0 (q : Nat) : Nat :=
  if q≤181 then
    if q≤79 then
      if q≤41 then
        if q≤23 then
          if q≤11 then
            if q≤7 then
              if q=7 then 16864 else 501
            else
              if q=11 then 26668 else 501
          else
            if q≤19 then
              if q=19 then 43138 else 501
            else
              if q=23 then 5465 else 501
        else
          if q≤31 then
            if q≤29 then
              if q=29 then 2662 else 501
            else
              if q=31 then 18992 else 501
          else
            if q≤37 then
              if q=37 then 15687 else 501
            else
              if q=41 then 7682 else 501
      else
        if q≤59 then
          if q≤47 then
            if q≤43 then
              if q=43 then 3334 else 501
            else
              if q=47 then 2667 else 501
          else
            if q≤53 then
              if q=53 then 7631 else 501
            else
              if q=59 then 1544 else 501
        else
          if q≤67 then
            if q≤61 then
              if q=61 then 2556 else 501
            else
              if q=67 then 2137 else 501
          else
            if q≤71 then
              if q=71 then 4037 else 501
            else
              if q≤73 then
                if q=73 then 1961 else 501
              else
                if q=79 then 10393 else 501
    else
      if q≤131 then
        if q≤101 then
          if q≤89 then
            if q≤83 then
              if q=83 then 6061 else 501
            else
              if q=89 then 1407 else 501
          else
            if q≤97 then
              if q=97 then 6487 else 501
            else
              if q=101 then 901 else 501
        else
          if q≤107 then
            if q≤103 then
              if q=103 then 2434 else 501
            else
              if q=107 then 551 else 501
          else
            if q≤113 then
              if q=113 then 633 else 501
            else
              if q≤127 then
                if q=127 then 1127 else 501
              else
                if q=131 then 2415 else 501
      else
        if q≤151 then
          if q≤139 then
            if q≤137 then
              if q=137 then 3664 else 501
            else
              if q=139 then 4128 else 501
          else
            if q≤149 then
              if q=149 then 840 else 501
            else
              if q=151 then 947 else 501
        else
          if q≤163 then
            if q≤157 then
              if q=157 then 3998 else 501
            else
              if q=163 then 1537 else 501
          else
            if q≤167 then
              if q=167 then 750 else 501
            else
              if q≤173 then
                if q=173 then 2899 else 501
              else
                if q=181 then 1384 else 501
  else
    if q≤331 then
      if q≤239 then
        if q≤211 then
          if q≤197 then
            if q≤193 then
              if q=193 then 1298 else 501
            else
              if q=197 then 2545 else 501
          else
            if q≤199 then
              if q=199 then 3022 else 501
            else
              if q=211 then 2878 else 501
        else
          if q≤227 then
            if q≤223 then
              if q=223 then 1123 else 501
            else
              if q=227 then 2208 else 501
          else
            if q≤229 then
              if q=229 then 2691 else 501
            else
              if q≤233 then
                if q=233 then 537 else 501
              else
                if q=239 then 524 else 501
      else
        if q≤277 then
          if q≤263 then
            if q≤241 then
              if q=241 then 594 else 501
            else
              if q=263 then 1905 else 501
          else
            if q≤271 then
              if q=271 then 2351 else 501
            else
              if q=277 then 516 else 501
        else
          if q≤293 then
            if q≤281 then
              if q=281 then 1783 else 501
            else
              if q=293 then 1710 else 501
          else
            if q≤307 then
              if q=307 then 3268 else 501
            else
              if q≤313 then
                if q=313 then 800 else 501
              else
                if q=331 then 3031 else 501
    else
      if q≤439 then
        if q≤379 then
          if q≤349 then
            if q≤337 then
              if q=337 then 2977 else 501
            else
              if q=349 then 717 else 501
          else
            if q≤367 then
              if q=367 then 2733 else 501
            else
              if q=379 then 2646 else 501
        else
          if q≤409 then
            if q≤383 then
              if q=383 then 1308 else 501
            else
              if q=409 then 612 else 501
          else
            if q≤431 then
              if q=431 then 1162 else 501
            else
              if q≤433 then
                if q=433 then 578 else 501
              else
                if q=439 then 2284 else 501
      else
        if q≤521 then
          if q≤499 then
            if q≤467 then
              if q=467 then 1072 else 501
            else
              if q=499 then 2009 else 501
          else
            if q≤503 then
              if q=503 then 996 else 501
            else
              if q=521 then 961 else 501
        else
          if q≤563 then
            if q≤547 then
              if q=547 then 1832 else 501
            else
              if q=563 then 889 else 501
          else
            if q≤577 then
              if q=577 then 1737 else 501
            else
              if q≤587 then
                if q=587 then 853 else 501
              else
                if q=593 then 844 else 501

def fee1 (q : Nat) : Nat :=
  if q≤181 then
    if q≤79 then
      if q≤37 then
        if q≤19 then
          if q≤11 then
            if q≤7 then
              if q=7 then 90026 else 501
            else
              if q=11 then 4653 else 501
          else
            if q≤13 then
              if q=13 then 12167 else 501
            else
              if q=19 then 41618 else 501
        else
          if q≤29 then
            if q≤23 then
              if q=23 then 5465 else 501
            else
              if q=29 then 2662 else 501
          else
            if q≤31 then
              if q=31 then 18992 else 501
            else
              if q=37 then 14207 else 501
      else
        if q≤59 then
          if q≤47 then
            if q≤41 then
              if q=41 then 7682 else 501
            else
              if q=47 then 2667 else 501
          else
            if q≤53 then
              if q=53 then 7631 else 501
            else
              if q=59 then 1544 else 501
        else
          if q≤67 then
            if q≤61 then
              if q=61 then 2556 else 501
            else
              if q=67 then 1150 else 501
          else
            if q≤71 then
              if q=71 then 4037 else 501
            else
              if q=79 then 10393 else 501
    else
      if q≤127 then
        if q≤101 then
          if q≤89 then
            if q≤83 then
              if q=83 then 6061 else 501
            else
              if q=89 then 1407 else 501
          else
            if q≤97 then
              if q=97 then 6487 else 501
            else
              if q=101 then 901 else 501
        else
          if q≤107 then
            if q≤103 then
              if q=103 then 2434 else 501
            else
              if q=107 then 551 else 501
          else
            if q≤109 then
              if q=109 then 707 else 501
            else
              if q=127 then 607 else 501
      else
        if q≤149 then
          if q≤137 then
            if q≤131 then
              if q=131 then 2415 else 501
            else
              if q=137 then 3664 else 501
          else
            if q≤139 then
              if q=139 then 4113 else 501
            else
              if q=149 then 840 else 501
        else
          if q≤163 then
            if q≤157 then
              if q=157 then 3998 else 501
            else
              if q=163 then 1537 else 501
          else
            if q≤167 then
              if q=167 then 750 else 501
            else
              if q≤173 then
                if q=173 then 2899 else 501
              else
                if q=181 then 1384 else 501
  else
    if q≤337 then
      if q≤233 then
        if q≤211 then
          if q≤197 then
            if q≤193 then
              if q=193 then 1298 else 501
            else
              if q=197 then 2545 else 501
          else
            if q≤199 then
              if q=199 then 3022 else 501
            else
              if q=211 then 2878 else 501
        else
          if q≤227 then
            if q≤223 then
              if q=223 then 1123 else 501
            else
              if q=227 then 2208 else 501
          else
            if q≤229 then
              if q=229 then 2691 else 501
            else
              if q=233 then 537 else 501
      else
        if q≤281 then
          if q≤263 then
            if q≤239 then
              if q=239 then 524 else 501
            else
              if q=263 then 1905 else 501
          else
            if q≤271 then
              if q=271 then 2351 else 501
            else
              if q=281 then 1783 else 501
        else
          if q≤307 then
            if q≤293 then
              if q=293 then 1710 else 501
            else
              if q=307 then 3268 else 501
          else
            if q≤313 then
              if q=313 then 800 else 501
            else
              if q≤331 then
                if q=331 then 3031 else 501
              else
                if q=337 then 2977 else 501
    else
      if q≤439 then
        if q≤383 then
          if q≤367 then
            if q≤349 then
              if q=349 then 717 else 501
            else
              if q=367 then 2733 else 501
          else
            if q≤379 then
              if q=379 then 2646 else 501
            else
              if q=383 then 1308 else 501
        else
          if q≤431 then
            if q≤409 then
              if q=409 then 612 else 501
            else
              if q=431 then 1162 else 501
          else
            if q≤433 then
              if q=433 then 578 else 501
            else
              if q=439 then 2284 else 501
      else
        if q≤521 then
          if q≤499 then
            if q≤467 then
              if q=467 then 1072 else 501
            else
              if q=499 then 2009 else 501
          else
            if q≤503 then
              if q=503 then 996 else 501
            else
              if q=521 then 961 else 501
        else
          if q≤563 then
            if q≤547 then
              if q=547 then 1832 else 501
            else
              if q=563 then 889 else 501
          else
            if q≤577 then
              if q=577 then 1737 else 501
            else
              if q≤587 then
                if q=587 then 853 else 501
              else
                if q=593 then 844 else 501

def fee2 (q : Nat) : Nat :=
  if q≤181 then
    if q≤79 then
      if q≤37 then
        if q≤19 then
          if q≤11 then
            if q≤7 then
              if q=7 then 90026 else 501
            else
              if q=11 then 25091 else 501
          else
            if q≤13 then
              if q=13 then 12167 else 501
            else
              if q=19 then 41618 else 501
        else
          if q≤29 then
            if q≤23 then
              if q=23 then 5465 else 501
            else
              if q=29 then 2662 else 501
          else
            if q≤31 then
              if q=31 then 2021 else 501
            else
              if q=37 then 14207 else 501
      else
        if q≤53 then
          if q≤43 then
            if q≤41 then
              if q=41 then 7682 else 501
            else
              if q=43 then 1793 else 501
          else
            if q≤47 then
              if q=47 then 2667 else 501
            else
              if q=53 then 7631 else 501
        else
          if q≤67 then
            if q≤59 then
              if q=59 then 738 else 501
            else
              if q=67 then 1150 else 501
          else
            if q≤71 then
              if q=71 then 4037 else 501
            else
              if q=79 then 10393 else 501
    else
      if q≤127 then
        if q≤101 then
          if q≤89 then
            if q≤83 then
              if q=83 then 6061 else 501
            else
              if q=89 then 1407 else 501
          else
            if q≤97 then
              if q=97 then 6487 else 501
            else
              if q=101 then 583 else 501
        else
          if q≤107 then
            if q≤103 then
              if q=103 then 2434 else 501
            else
              if q=107 then 551 else 501
          else
            if q≤109 then
              if q=109 then 707 else 501
            else
              if q=127 then 607 else 501
      else
        if q≤149 then
          if q≤137 then
            if q≤131 then
              if q=131 then 2415 else 501
            else
              if q=137 then 3664 else 501
          else
            if q≤139 then
              if q=139 then 4113 else 501
            else
              if q=149 then 840 else 501
        else
          if q≤163 then
            if q≤157 then
              if q=157 then 3998 else 501
            else
              if q=163 then 1537 else 501
          else
            if q≤167 then
              if q=167 then 750 else 501
            else
              if q≤173 then
                if q=173 then 2899 else 501
              else
                if q=181 then 1384 else 501
  else
    if q≤337 then
      if q≤233 then
        if q≤211 then
          if q≤197 then
            if q≤193 then
              if q=193 then 1298 else 501
            else
              if q=197 then 2545 else 501
          else
            if q≤199 then
              if q=199 then 3022 else 501
            else
              if q=211 then 2878 else 501
        else
          if q≤227 then
            if q≤223 then
              if q=223 then 1123 else 501
            else
              if q=227 then 2208 else 501
          else
            if q≤229 then
              if q=229 then 2691 else 501
            else
              if q=233 then 537 else 501
      else
        if q≤281 then
          if q≤263 then
            if q≤239 then
              if q=239 then 524 else 501
            else
              if q=263 then 1905 else 501
          else
            if q≤271 then
              if q=271 then 2351 else 501
            else
              if q=281 then 1783 else 501
        else
          if q≤307 then
            if q≤293 then
              if q=293 then 1710 else 501
            else
              if q=307 then 3268 else 501
          else
            if q≤313 then
              if q=313 then 800 else 501
            else
              if q≤331 then
                if q=331 then 3031 else 501
              else
                if q=337 then 2977 else 501
    else
      if q≤439 then
        if q≤383 then
          if q≤367 then
            if q≤349 then
              if q=349 then 717 else 501
            else
              if q=367 then 2733 else 501
          else
            if q≤379 then
              if q=379 then 2646 else 501
            else
              if q=383 then 1308 else 501
        else
          if q≤431 then
            if q≤409 then
              if q=409 then 612 else 501
            else
              if q=431 then 1162 else 501
          else
            if q≤433 then
              if q=433 then 578 else 501
            else
              if q=439 then 2284 else 501
      else
        if q≤521 then
          if q≤499 then
            if q≤467 then
              if q=467 then 1072 else 501
            else
              if q=499 then 2009 else 501
          else
            if q≤503 then
              if q=503 then 996 else 501
            else
              if q=521 then 961 else 501
        else
          if q≤563 then
            if q≤547 then
              if q=547 then 1832 else 501
            else
              if q=563 then 889 else 501
          else
            if q≤577 then
              if q=577 then 1737 else 501
            else
              if q≤587 then
                if q=587 then 853 else 501
              else
                if q=593 then 844 else 501

def fee3 (q : Nat) : Nat :=
  if q≤181 then
    if q≤79 then
      if q≤37 then
        if q≤19 then
          if q≤11 then
            if q≤7 then
              if q=7 then 90026 else 501
            else
              if q=11 then 25091 else 501
          else
            if q≤13 then
              if q=13 then 12167 else 501
            else
              if q=19 then 41618 else 501
        else
          if q≤29 then
            if q≤23 then
              if q=23 then 5465 else 501
            else
              if q=29 then 2662 else 501
          else
            if q≤31 then
              if q=31 then 18992 else 501
            else
              if q=37 then 14207 else 501
      else
        if q≤53 then
          if q≤43 then
            if q≤41 then
              if q=41 then 7682 else 501
            else
              if q=43 then 1793 else 501
          else
            if q≤47 then
              if q=47 then 2667 else 501
            else
              if q=53 then 7631 else 501
        else
          if q≤61 then
            if q≤59 then
              if q=59 then 738 else 501
            else
              if q=61 then 2556 else 501
          else
            if q≤71 then
              if q=71 then 4037 else 501
            else
              if q=79 then 10393 else 501
    else
      if q≤127 then
        if q≤101 then
          if q≤89 then
            if q≤83 then
              if q=83 then 6061 else 501
            else
              if q=89 then 1407 else 501
          else
            if q≤97 then
              if q=97 then 6487 else 501
            else
              if q=101 then 583 else 501
        else
          if q≤107 then
            if q≤103 then
              if q=103 then 2434 else 501
            else
              if q=107 then 551 else 501
          else
            if q≤109 then
              if q=109 then 707 else 501
            else
              if q=127 then 607 else 501
      else
        if q≤149 then
          if q≤137 then
            if q≤131 then
              if q=131 then 2415 else 501
            else
              if q=137 then 3664 else 501
          else
            if q≤139 then
              if q=139 then 4113 else 501
            else
              if q=149 then 840 else 501
        else
          if q≤163 then
            if q≤157 then
              if q=157 then 3998 else 501
            else
              if q=163 then 1537 else 501
          else
            if q≤167 then
              if q=167 then 750 else 501
            else
              if q≤173 then
                if q=173 then 2899 else 501
              else
                if q=181 then 1384 else 501
  else
    if q≤337 then
      if q≤233 then
        if q≤211 then
          if q≤197 then
            if q≤193 then
              if q=193 then 1298 else 501
            else
              if q=197 then 2545 else 501
          else
            if q≤199 then
              if q=199 then 3022 else 501
            else
              if q=211 then 2878 else 501
        else
          if q≤227 then
            if q≤223 then
              if q=223 then 1123 else 501
            else
              if q=227 then 2208 else 501
          else
            if q≤229 then
              if q=229 then 2691 else 501
            else
              if q=233 then 537 else 501
      else
        if q≤281 then
          if q≤263 then
            if q≤239 then
              if q=239 then 524 else 501
            else
              if q=263 then 1905 else 501
          else
            if q≤271 then
              if q=271 then 2351 else 501
            else
              if q=281 then 1783 else 501
        else
          if q≤307 then
            if q≤293 then
              if q=293 then 1710 else 501
            else
              if q=307 then 3268 else 501
          else
            if q≤313 then
              if q=313 then 800 else 501
            else
              if q≤331 then
                if q=331 then 3031 else 501
              else
                if q=337 then 2977 else 501
    else
      if q≤439 then
        if q≤383 then
          if q≤367 then
            if q≤349 then
              if q=349 then 717 else 501
            else
              if q=367 then 2733 else 501
          else
            if q≤379 then
              if q=379 then 2646 else 501
            else
              if q=383 then 1308 else 501
        else
          if q≤431 then
            if q≤409 then
              if q=409 then 612 else 501
            else
              if q=431 then 1162 else 501
          else
            if q≤433 then
              if q=433 then 578 else 501
            else
              if q=439 then 2284 else 501
      else
        if q≤521 then
          if q≤499 then
            if q≤467 then
              if q=467 then 1072 else 501
            else
              if q=499 then 2009 else 501
          else
            if q≤503 then
              if q=503 then 996 else 501
            else
              if q=521 then 961 else 501
        else
          if q≤563 then
            if q≤547 then
              if q=547 then 1832 else 501
            else
              if q=563 then 889 else 501
          else
            if q≤577 then
              if q=577 then 1737 else 501
            else
              if q≤587 then
                if q=587 then 853 else 501
              else
                if q=593 then 844 else 501

def amt (s q : Nat) : Nat :=
  if 600<q then 1000000 else max 501 (match s with
    | 0 => fee0 q
    | 1 => fee1 q
    | 2 => fee2 q
    | _ => fee3 q)

def target : Nat→Nat
  | 0 => 13
  | 1 => 43
  | 2 => 61
  | _ => 67

def Allowed (s p : Nat) : Prop :=
  p≠17 ∧ (p%3=1 ∨ p=11) ∧ p≠target s ∧ (p+1)%target s≠0 ∧ (p+1)%5≠0 ∧
  (s<1 ∨ p=13 ∨ (p+1)%7≠0) ∧ (s<2 ∨ p=43 ∨ (p+1)%11≠0) ∧
    (s<3 ∨ p=61 ∨ (p+1)%31≠0)

instance (s p : Nat) : Decidable (Allowed s p) := by unfold Allowed; infer_instance
end UnitChain
